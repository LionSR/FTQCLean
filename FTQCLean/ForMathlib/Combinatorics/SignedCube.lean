/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.EndpointApproximation
import FTQCLean.ForMathlib.Combinatorics.KKL

/-!
# Signed averaging on the binary cube

Modify the antipodal map in at most t positions. A signed combination
of these translations approximates global averaging with spectral
error at most exp(−(t+1)²/(2(n+t+1))). We give a scalar quadratic form
estimate so that the same argument applies coordinate by coordinate
to vectors of test amplitudes.

Source for the method: Kondra et al., arXiv:2608.01308, Lemmas S1
and S3. Here we use a direct finite-difference approximation and keep
the constants explicit.
-/

open Finset Real Bonami KKL EndpointApproximation

namespace SignedCube

variable {n t : ℕ}

theorem wt_le (x : Fin n → Bool) : wt x ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

private theorem sum_high {f : ℕ → ℝ} (hf : step^[t] f = 0)
    (z : Fin n → Bool) (hz : t ≤ wt z) : ∑ x, f (wt x) * χ z x = 0 := by
  induction n generalizing t f with
  | zero =>
    have : t = 0 := Nat.eq_zero_of_le_zero (hz.trans (wt_le z))
    subst t
    change f = 0 at hf
    simp [hf]
  | succ n ih =>
    rcases t with _ | t
    · change f = 0 at hf
      simp [hf]
    rw [Bonami.sum_cons, ← Fin.cons_self_tail z]
    rw [← Fin.cons_self_tail z, wt_cons] at hz
    simp only [wt_cons, χ_cons, Bool.false_eq_true, Bool.and_false, Bool.and_true,
      ↓reduceIte, zero_add, one_mul, add_comm 1]
    cases he : z 0
    · rw [he] at hz
      have hh : step^[t + 1] (fun i => f (i + 1)) = 0 := by
        ext k
        rw [diff_shift, hf]
        rfl
      have h : t + 1 ≤ wt (Fin.tail z) := by simpa using hz
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, sum_add_distrib,
        ih hf _ h, ih hh _ h, add_zero]
    rw [he] at hz
    have h : t ≤ wt (Fin.tail z) := by simp at hz; omega
    rw [Function.iterate_succ_apply] at hf
    refine Eq.trans ?_ (ih hf _ h)
    refine sum_congr rfl fun x _ => ?_
    simp [step]
    ring

private theorem abs_char (y x : Fin n → Bool) : |χ y x| = 1 := by
  rw [χ, abs_prod]
  exact prod_eq_one fun i _ => by split <;> norm_num

/-- A signed weight for each set of agreements with the original point. -/
noncomputable def coeff (n t : ℕ) (z : Fin n → Bool) : ℝ :=
  fhat (fun x => kernel n t (wt x)) z

theorem coeff_zero {z : Fin n → Bool} (hz : t < wt z) : coeff n t z = 0 := by
  rw [coeff, fhat, sum_high (kernel_deg n t) z hz, zero_div]

private theorem abs_coeff_le (t : ℕ) (z : Fin n → Bool) : |coeff n t z| ≤ 1 := by
  rw [coeff, fhat, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
    div_le_iff₀ (by positivity), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun x _ => ?_)).trans_eq ?_
  · rw [abs_mul, abs_char, mul_one]
    exact abs_kernel_le _ (wt_le _)
  simp

private theorem weight_sum (x : ℝ) (n : ℕ) :
    ∑ z : Fin n → Bool, x ^ wt z = (1 + x) ^ n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [Bonami.sum_cons]
    simp only [wt_cons, Bool.false_eq_true, ↓reduceIte, zero_add, pow_add,
      sum_add_distrib, ← mul_sum, ih, pow_succ']
    ring

/-- A convenient bound on the sum of absolute coefficients. -/
theorem sum_abs_le (n t : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ∑ z, |coeff n t z| ≤ (1 + x) ^ n / x ^ t := by
  rw [le_div_iff₀ (by positivity), sum_mul, ← weight_sum]
  refine sum_le_sum fun z _ => ?_
  rcases le_or_gt (wt z) t with h | h
  · exact (mul_le_of_le_one_left (by positivity : 0 ≤ x ^ t) (abs_coeff_le t z)).trans
      (pow_le_pow_of_le_one hx.le hx' h)
  rw [coeff_zero h, abs_zero, zero_mul]
  exact pow_nonneg hx.le _

/-- Exchange the two choices in every coordinate except z. -/
def opposite (x z : Fin n → Bool) (i : Fin n) : Bool :=
  xor (xor (x i) (z i)) true

theorem opposite_agree (x z : Fin n → Bool) (i : Fin n) :
    x i = opposite x z i ↔ z i = true := by
  unfold opposite
  cases x i <;> cases z i <;> decide

@[simp] theorem opposite_twice (x z : Fin n → Bool) : opposite (opposite x z) z = x := by
  ext i
  simp [opposite]

theorem sum_opposite (z : Fin n → Bool) {A : Type*} [AddCommMonoid A]
    (f : (Fin n → Bool) → A) : ∑ x, f (opposite x z) = ∑ x, f x := by
  have h : Function.Involutive (fun x => opposite x z) := fun x => opposite_twice x z
  exact Equiv.sum_comp (h.toPerm _) f

private theorem char_opposite (y x z : Fin n → Bool) :
    χ y (opposite x z) = χ y x * χ z y * χ (fun _ => true) y := by
  rw [χ_comm y x, χ_mul, χ_mul, χ_comm y]
  rfl

private theorem fhat_opposite (f : (Fin n → Bool) → ℝ) (y z : Fin n → Bool) :
    fhat (fun x => f (opposite x z)) y = fhat f y * χ z y * χ (fun _ => true) y := by
  rw [fhat, ← sum_opposite z (fun x => f (opposite x z) * χ y x), fhat]
  simp only [opposite_twice, char_opposite, ← mul_assoc, ← sum_mul, div_mul_eq_mul_div]

private theorem signed_parseval (f : (Fin n → Bool) → ℝ) (t : ℕ) :
    ∑ z, coeff n t z * ∑ x, f x * f (opposite x z) =
      2 ^ n * ∑ y, fhat f y ^ 2 * χ (fun _ => true) y * kernel n t (wt y) := by
  have h (z) := parseval f (fun x => f (opposite x z))
  simp_rw [h, fhat_opposite, mul_left_comm (coeff n t _) ((2 : ℝ) ^ n), ← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hi : ∑ z, coeff n t z * χ z y = kernel n t (wt y) :=
    inversion (fun x => kernel n t (wt x)) y
  rw [← hi, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  ring

/-- Spectral error of the signed average. -/
noncomputable def error (n t : ℕ) : ℝ :=
  exp (-((t + 1 : ℝ) ^ 2) / (2 * (n + t + 1)))

private theorem spectral (ht : t ≤ n) (y : Fin n → Bool) :
    (if y = zero then (1 : ℝ) else 0) ≤
      error n t + χ (fun _ => true) y * kernel n t (wt y) := by
  have h := abs_error_le ht (wt_le y)
  simp only [wt_eq_zero_iff] at h
  unfold error
  split_ifs at h ⊢ with hy
  · subst y
    have hc : χ (fun _ => true) (zero : Fin n → Bool) = 1 := by simp [χ, zero]
    rw [hc]
    linarith only [(abs_le.1 h).1]
  rw [sub_zero] at h
  have h' := neg_le_abs (χ (fun _ => true) y * kernel n t (wt y))
  rw [abs_mul, abs_char, one_mul] at h'
  linarith only [h', h]

/-- The scalar inequality behind signed averaging. Only pairs
agreeing on at most t positions have nonzero coefficients. -/
theorem quadratic (ht : t ≤ n) (f : (Fin n → Bool) → ℝ) :
    (∑ x, f x) ^ 2 ≤ 2 ^ n *
      (error n t * (∑ x, f x * f x) +
        ∑ z, coeff n t z * ∑ x, f x * f (opposite x z)) := by
  have h₀ : ∑ x, f x = 2 ^ n * fhat f zero := by
    rw [fhat, mul_div_cancel₀ _ (by positivity)]
    simp [χ, zero]
  have hm : fhat f zero ^ 2 ≤ ∑ y, fhat f y ^ 2 *
      (error n t + χ (fun _ => true) y * kernel n t (wt y)) := by
    have hs := sum_le_sum (s := univ) fun y _ =>
      mul_le_mul_of_nonneg_left (spectral ht y) (sq_nonneg (fhat f y))
    simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using hs
  simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc, sq] at hm
  rw [h₀, parseval, signed_parseval]
  simp only [sq, ← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (2 : ℝ) ^ n * 2 ^ n by positivity)]

end SignedCube
