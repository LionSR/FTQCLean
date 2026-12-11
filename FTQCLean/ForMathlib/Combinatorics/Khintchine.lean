/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Bonami
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rademacher sums: Khintchine's inequality and anti-concentration

Let `S(ε) = ∑ᵢ aᵢ εᵢ` with independent uniform signs `εᵢ = ±1` (encoded as `x : Fin n → Bool`),
and `σ² = ∑ᵢ aᵢ²`.

* `Khintchine.sum_sq`: `𝔼 S² = σ²`.
* `Khintchine.sum_four_le` (the sharp fourth moment): `𝔼 S⁴ ≤ 3 σ⁴`. The constant `3` is the
  Gaussian fourth moment, attained in the limit of many equal coefficients.
* `Khintchine.sigma_le_sqrt_three_mul` (**Khintchine's inequality in `L¹`**, with constant
  `1/√3`): `σ ≤ √3 · 𝔼 |S|`. (The optimal constant `1/√2` is Szarek's theorem.)
* `Khintchine.card_large_ge` (**Paley–Zygmund anti-concentration**): for `0 ≤ θ ≤ 1`,
  `Pr[S² > θ σ²] ≥ (1 - θ)²/3`.

**Proofs.** The moments follow by induction on `n`: averaging over the new sign kills the odd
powers, so `𝔼 (T + aε)⁴ = 𝔼 T⁴ + 6a² 𝔼 T² + a⁴ ≤ 3 (𝔼 T² + a²)²`. The `L¹` bound uses
Cauchy–Schwarz twice, `(𝔼 S²)² ≤ 𝔼|S| 𝔼|S|³` and `(𝔼 |S|³)² ≤ 𝔼 S² 𝔼 S⁴`, so
`(𝔼 S²)⁴ ≤ 3 (𝔼|S|)² (𝔼 S²)³`. Paley–Zygmund splits `𝔼 S²` on the event `S² > θσ²` and uses
Cauchy–Schwarz there.

## References

* A. Khintchine, *Über dyadische Brüche*, Math. Z. 18 (1923).
* R. E. A. C. Paley and A. Zygmund, *A note on analytic functions in the unit circle*, Proc.
  Camb. Phil. Soc. 28 (1932).
* R. O'Donnell, *Analysis of Boolean Functions*, Section 9.1.
-/

open Finset

namespace Khintchine

variable {n : ℕ}

/-- The sign `±1` of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The Rademacher sum `S(x) = ∑ᵢ aᵢ sgn(xᵢ)`. -/
def S (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∑ i, a i * sgn (x i)

theorem S_cons (a : Fin (n + 1) → ℝ) (b : Bool) (x : Fin n → Bool) :
    S a (Fin.cons b x) = a 0 * sgn b + S (fun i => a i.succ) x := by
  simp [S, Fin.sum_univ_succ]

/-- **Second moment**: `∑ₓ S(x)² = 2ⁿ σ²`. -/
theorem sum_sq : ∀ {n : ℕ} (a : Fin n → ℝ), ∑ x, S a x ^ 2 = 2 ^ n * ∑ i, a i ^ 2
  | 0, a => by simp [S]
  | n + 1, a => by
    rw [Bonami.sum_cons]
    simp only [S_cons, sgn, Bool.false_eq_true, ↓reduceIte]
    have ih := sum_sq (fun i => a i.succ)
    have : ∀ x : Fin n → Bool, (a 0 * -1 + S (fun i => a i.succ) x) ^ 2 +
        (a 0 * 1 + S (fun i => a i.succ) x) ^ 2 = 2 * a 0 ^ 2 + 2 * S (fun i => a i.succ) x ^ 2 :=
      fun x => by ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ih, Fin.sum_univ_succ]
    push_cast
    ring

/-- **The sharp fourth moment**: `∑ₓ S(x)⁴ ≤ 3 · 2ⁿ σ⁴`. -/
theorem sum_four_le : ∀ {n : ℕ} (a : Fin n → ℝ),
    ∑ x, S a x ^ 4 ≤ 3 * 2 ^ n * (∑ i, a i ^ 2) ^ 2
  | 0, a => by simp [S]
  | n + 1, a => by
    have ih := sum_four_le (fun i => a i.succ)
    have h2 := sum_sq (fun i => a i.succ)
    rw [Bonami.sum_cons]
    simp only [S_cons, sgn, Bool.false_eq_true, ↓reduceIte]
    set T := S fun i => a i.succ
    set c := a 0
    have : ∀ x : Fin n → Bool, (c * -1 + T x) ^ 4 + (c * 1 + T x) ^ 4 =
        2 * T x ^ 4 + 12 * c ^ 2 * T x ^ 2 + 2 * c ^ 4 := fun x => by ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, h2, Fin.sum_univ_succ]
    set s := ∑ i : Fin n, a i.succ ^ 2
    have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    have hc : a 0 = c := rfl
    rw [hc]
    push_cast
    rw [show (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n]
    nlinarith [mul_nonneg hN.le (mul_nonneg (sq_nonneg c) hs), mul_nonneg hN.le (pow_nonneg
      (sq_nonneg c) 2)]

/-- `(∑ S²)² ≤ (∑ |S|)(∑ |S|³)`, by Cauchy–Schwarz. -/
theorem cs1 (a : Fin n → ℝ) :
    (∑ x, S a x ^ 2) ^ 2 ≤ (∑ x, |S a x|) * ∑ x, |S a x| ^ 3 := by
  have := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt |S a x|)
    (fun x => Real.sqrt |S a x| * |S a x|)
  have e1 : ∀ x, Real.sqrt |S a x| * (Real.sqrt |S a x| * |S a x|) = S a x ^ 2 := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
  have e2 : ∀ x, Real.sqrt |S a x| ^ 2 = |S a x| := fun x => Real.sq_sqrt (abs_nonneg _)
  have e3 : ∀ x, (Real.sqrt |S a x| * |S a x|) ^ 2 = |S a x| ^ 3 := fun x => by
    rw [mul_pow, e2]; ring
  simp only [e1, e2, e3] at this
  exact this

/-- `(∑ |S|³)² ≤ (∑ S²)(∑ S⁴)`, by Cauchy–Schwarz. -/
theorem cs2 (a : Fin n → ℝ) :
    (∑ x, |S a x| ^ 3) ^ 2 ≤ (∑ x, S a x ^ 2) * ∑ x, S a x ^ 4 := by
  have := sum_mul_sq_le_sq_mul_sq univ (fun x => |S a x|) (fun x => |S a x| ^ 2)
  have e1 : ∀ x, |S a x| * |S a x| ^ 2 = |S a x| ^ 3 := fun x => by ring
  have e2 : ∀ x, |S a x| ^ 2 = S a x ^ 2 := fun x => sq_abs _
  have e3 : ∀ x, (|S a x| ^ 2) ^ 2 = S a x ^ 4 := fun x => by rw [e2]; ring
  simp only [e1, e3] at this
  simpa only [e2] using this

/-- **Khintchine's inequality in `L¹`**: `σ ≤ √3 · 𝔼 |S|`, i.e.
`2ⁿ √(∑ aᵢ²) ≤ √3 ∑ₓ |S(x)|`. -/
theorem sigma_le_sqrt_three_mul (a : Fin n → ℝ) :
    2 ^ n * Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt 3 * ∑ x, |S a x| := by
  set σ2 := ∑ i, a i ^ 2
  set N : ℝ := 2 ^ n
  have hN : 0 < N := by positivity
  set e1 := ∑ x, |S a x|
  set e3 := ∑ x, |S a x| ^ 3
  have he1 : 0 ≤ e1 := sum_nonneg fun _ _ => abs_nonneg _
  have he3 : 0 ≤ e3 := sum_nonneg fun _ _ => by positivity
  have hσ : 0 ≤ σ2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ x, S a x ^ 2 = N * σ2 := sum_sq a
  have h4 := sum_four_le a
  have c1 := cs1 a
  have c2 := cs2 a
  rw [h2] at c1 c2
  change (N * σ2) ^ 2 ≤ e1 * e3 at c1
  change e3 ^ 2 ≤ N * σ2 * ∑ x, S a x ^ 4 at c2
  have h4' : ∑ x, S a x ^ 4 ≤ 3 * N * σ2 ^ 2 := h4
  -- `(N σ²)⁴ ≤ e1² e3² ≤ e1² · 3 N² σ⁶`, so `N² σ² ≤ 3 e1²`
  have key : N ^ 2 * σ2 ≤ 3 * e1 ^ 2 := by
    rcases eq_or_lt_of_le hσ with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    have hA : 0 < N * σ2 := mul_pos hN hpos
    have h34 : e3 ^ 2 ≤ 3 * N ^ 2 * σ2 ^ 3 := by
      have := c2.trans (mul_le_mul_of_nonneg_left h4' hA.le)
      nlinarith
    have h5 : (N * σ2) ^ 4 ≤ e1 ^ 2 * (3 * N ^ 2 * σ2 ^ 3) := by
      have h7 := pow_le_pow_left₀ (by positivity) c1 2
      have h6 : (N * σ2) ^ 4 ≤ e1 ^ 2 * e3 ^ 2 := by
        calc (N * σ2) ^ 4 = ((N * σ2) ^ 2) ^ 2 := by ring
          _ ≤ (e1 * e3) ^ 2 := h7
          _ = e1 ^ 2 * e3 ^ 2 := by ring
      exact h6.trans (mul_le_mul_of_nonneg_left h34 (sq_nonneg _))
    have hB : 0 < N ^ 2 * σ2 ^ 3 := by positivity
    have : N ^ 2 * σ2 ^ 3 * (N ^ 2 * σ2) ≤ N ^ 2 * σ2 ^ 3 * (3 * e1 ^ 2) := by
      have e : (N * σ2) ^ 4 = N ^ 2 * σ2 ^ 3 * (N ^ 2 * σ2) := by ring
      rw [← e]; linarith
    exact le_of_mul_le_mul_left this hB
  have hsq : (N * Real.sqrt σ2) ^ 2 ≤ (Real.sqrt 3 * e1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hσ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact key
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

/-- **Paley–Zygmund anti-concentration**: if `σ² > 0` and `0 ≤ θ ≤ 1`, then
`Pr[S² > θ σ²] ≥ (1 - θ)²/3`, i.e. `(1 - θ)² 2ⁿ ≤ 3 #{x : S(x)² > θ σ²}`. -/
theorem card_large_ge (a : Fin n → ℝ) (hσ : 0 < ∑ i, a i ^ 2) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * 2 ^ n ≤ 3 * #{x | θ * ∑ i, a i ^ 2 < S a x ^ 2} := by
  classical
  set σ2 := ∑ i, a i ^ 2
  set N : ℝ := 2 ^ n
  have hN : 0 < N := by positivity
  set A := (univ : Finset (Fin n → Bool)).filter fun x => θ * σ2 < S a x ^ 2
  have h2 : ∑ x, S a x ^ 2 = N * σ2 := sum_sq a
  have h4 : ∑ x, S a x ^ 4 ≤ 3 * N * σ2 ^ 2 := sum_four_le a
  -- split the second moment on `A`
  have hsplit : ∑ x, S a x ^ 2 = ∑ x ∈ A, S a x ^ 2 + ∑ x ∈ univ.filter
      (fun x => ¬ θ * σ2 < S a x ^ 2), S a x ^ 2 := (sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall : ∑ x ∈ univ.filter (fun x => ¬ θ * σ2 < S a x ^ 2), S a x ^ 2 ≤ θ * σ2 * N := by
    calc _ ≤ ∑ _x ∈ univ.filter (fun x => ¬ θ * σ2 < S a x ^ 2), θ * σ2 :=
          sum_le_sum fun x hx => not_lt.mp (mem_filter.mp hx).2
      _ ≤ ∑ _x : Fin n → Bool, θ * σ2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = θ * σ2 * N := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]; push_cast [N]; ring
  have hA : (1 - θ) * (N * σ2) ≤ ∑ x ∈ A, S a x ^ 2 := by nlinarith
  -- Cauchy–Schwarz on `A`
  have hcs : (∑ x ∈ A, S a x ^ 2) ^ 2 ≤ #A * ∑ x ∈ A, S a x ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => S a x ^ 2)
    simpa only [← pow_mul] using this
  have h4A : ∑ x ∈ A, S a x ^ 4 ≤ 3 * N * σ2 ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans h4
  have hlhs : 0 ≤ (1 - θ) * (N * σ2) := mul_nonneg (by linarith) (by positivity)
  have hsq : ((1 - θ) * (N * σ2)) ^ 2 ≤ #A * (3 * N * σ2 ^ 2) :=
    (pow_le_pow_left₀ hlhs hA 2).trans (hcs.trans
      (mul_le_mul_of_nonneg_left h4A (Nat.cast_nonneg _)))
  have hB : 0 < N * σ2 ^ 2 := by positivity
  have : N * σ2 ^ 2 * ((1 - θ) ^ 2 * N) ≤ N * σ2 ^ 2 * (3 * #A) := by
    have e1 : ((1 - θ) * (N * σ2)) ^ 2 = N * σ2 ^ 2 * ((1 - θ) ^ 2 * N) := by ring
    have e2 : (#A : ℝ) * (3 * N * σ2 ^ 2) = N * σ2 ^ 2 * (3 * #A) := by ring
    rw [← e1, ← e2]; exact hsq
  exact le_of_mul_le_mul_left this hB

end Khintchine
