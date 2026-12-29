/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.BinomialFilter
import FTQCLean.ForMathlib.Coding.ExponentialFilter
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Signed shell filters

In a distribution weighted by the number of choices of `r` marked sites,
the remaining distance `j` carries multiplicity `choose (j+r) r`.
Compensate for this multiplicity with a Dirichlet polynomial, then
apply a signed filter to the remaining distance. At `D = 0` the convention
`j / 0 = 0` gives a constant envelope on a finite grid.
-/

open Real

namespace Polynomial

/-- Test for a weighted shell. The degree includes one pin per marked
site. Only the value at remaining distance zero may be positive. -/
structure ShellFilter (N ℓ D r : ℕ) (a : ℝ) where
  poly : ℝ[X]
  degree : r + poly.natDegree ≤ ℓ
  origin : exp a - (2 : ℝ) ^ (r / D) ≤ poly.eval 0
  nonpos : ∀ j : ℕ, 0 < j → j ≤ N → poly.eval (j : ℝ) ≤ 0
  envelope : ∀ j : ℕ, 0 < j → j ≤ N →
    -((2 : ℝ) ^ ((j + r) / D)) ≤ ((j + r).choose r : ℝ) * poly.eval (j : ℝ)

namespace ShellFilter

variable {N ℓ D r : ℕ} {a b : ℝ}

private theorem combine {f p : ℝ[X]} (hf₀ : f.eval 0 = 1)
    (hf : ∀ j : ℕ, 0 ≤ f.eval (j : ℝ))
    (hb : ∀ j : ℕ, 0 < j → j ≤ N → ((j + r).choose r : ℝ) * f.eval (j : ℝ) ≤
      exp (2 * (r : ℝ)) * 2 ^ (j / (2 * D)))
    (hp₀ : exp b - 1 ≤ p.eval 0)
    (hp : ∀ j : ℕ, 0 < j → j ≤ N →
      -((2 : ℝ) ^ (j / (2 * D))) ≤ p.eval (j : ℝ) ∧ p.eval (j : ℝ) ≤ 0)
    (hd : r + f.natDegree + p.natDegree ≤ ℓ) (ha : a + 2 * (r : ℝ) ≤ b) :
    Nonempty (ShellFilter N ℓ D r a) := by
  let c := exp (-(2 * (r : ℝ)))
  let q := C c * (f * p)
  have hc : 0 < c := exp_pos _
  have he (x : ℝ) : q.eval x = c * (f.eval x * p.eval x) := by simp [q]
  refine ⟨⟨q, ?_, ?_, fun j hj hj' => ?_, fun j hj hj' => ?_⟩⟩
  · rw [Nat.add_assoc] at hd
    exact (Nat.add_le_add_left ((natDegree_C_mul_le _ _).trans natDegree_mul_le) _).trans hd
  · rw [he, hf₀, one_mul]
    have h₁ : exp a ≤ c * exp b := by
      unfold c
      rw [← exp_add, exp_le_exp]
      linarith
    have h₂ : c ≤ (2 : ℝ) ^ (r / D) := le_trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (one_le_pow₀ (by norm_num))
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hp₀ hc.le]
  · rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le
      (mul_nonpos_of_nonneg_of_nonpos (hf j) (hp j hj hj').2)
  · let W := (2 : ℝ) ^ (j / (2 * D))
    have hw : 0 ≤ W := by unfold W; positivity
    have hsq : W * W ≤ (2 : ℝ) ^ ((j + r) / D) := by
      unfold W
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      rcases Nat.eq_zero_or_pos D with h₀ | hD
      · simp [h₀]
      rw [Nat.le_div_iff_mul_le hD]
      linarith only [Nat.div_mul_le_self j (2 * D), Nat.zero_le r]
    have hle : c * (((j + r).choose r : ℝ) * f.eval (j : ℝ)) ≤ W := by
      refine (mul_le_mul_of_nonneg_left (hb j hj hj') hc.le).trans_eq ?_
      rw [← mul_assoc, show c * exp (2 * (r : ℝ)) = 1 by
        unfold c; rw [← exp_add, neg_add_cancel, exp_zero], one_mul]
    have hn := mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) ((j + r).choose r)) (hf j))
    have hl : -W ≤ p.eval (j : ℝ) := (hp j hj hj').1
    rw [he]
    linarith only [hsq, mul_le_mul_of_nonneg_right hle hw,
      mul_le_mul_of_nonneg_left hl hn]

/-- **Finite grid.** The filter loses at most five bits per pinned
site, regardless of the length. If the advertised exponent is
nonpositive, the trivial mass estimate already suffices. -/
theorem finite (hn : 1 < N) (hl : ℓ ≤ N)
    (hr : 5 * (r : ℝ) * log 2 < (ℓ : ℝ) ^ 2 / (16 * N)) :
    Nonempty (ShellFilter N ℓ 0 r ((ℓ : ℝ) ^ 2 / (16 * N) - 5 * r * log 2)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show 0 ≤ (r : ℝ) * N by positivity)
  rw [lt_div_iff₀ (by positivity)] at hr
  have hr' : 9 * r * N < ℓ ^ 2 := by
    exact_mod_cast (show 9 * (r : ℝ) * N < (ℓ : ℝ) ^ 2 by
      linarith only [hr, hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hn'.le])
  have hrN : r ≤ N := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left hl 2, Nat.mul_le_mul_right N h.le]
  obtain ⟨f, hf, hf₀, hf', hb⟩ := HammingFilter.exists_binomial_filter hrN
  let u := r + f.natDegree
  let m := ℓ - u
  have hu : u ≤ ℓ := by
    by_contra! he
    exact (hf.trans_lt hr').not_ge (Nat.pow_le_pow_left he.le 2)
  have he : (ℓ : ℝ) = m + (u : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hu).symm
  obtain ⟨F⟩ := HammingFilter.quadratic (N := N) (b := 0) (ℓ := m) hn
    ((Nat.sub_le _ _).trans (by simpa using hl))
  refine combine (p := F.poly - 1) (b := (m : ℝ) ^ 2 / (8 * N)) hf₀ hf'
    (fun j _ hj => by simpa using hb j hj) ?_ ?_ ?_ ?_
  · rw [eval_sub, eval_one]
    exact sub_le_sub (by simpa using F.near 0 le_rfl) le_rfl
  · intro j hj hj'
    simp only [mul_zero, Nat.div_zero, pow_zero, eval_sub, eval_one]
    constructor <;> linarith [F.nonneg j hj', F.far j hj hj']
  · have hd : (F.poly - 1).natDegree ≤ m :=
      (natDegree_sub_le _ _).trans (max_le F.degree (by simp))
    change u + _ ≤ ℓ
    unfold m at hd
    omega
  · have hu' : (u : ℝ) ^ 2 ≤ 9 * r * (N : ℝ) := by exact_mod_cast hf
    field_simp
    nlinarith only [hu', hh, sq_nonneg ((m : ℝ) - u),
      congrArg (fun x : ℝ => x ^ 2) he, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hn'.le]

/-- **Exponential envelope.** No upper bound on the distance is needed.
Divide the growth budget between a signed filter and the binomial
multiplier, extrapolating each with scale `2D`. -/
theorem exponential (hD : 0 < D)
    (hr : 4 * (r : ℝ) * log 2 < (ℓ : ℝ) / (160 * D)) :
    Nonempty (ShellFilter N ℓ D r ((ℓ : ℝ) / (160 * D) - 4 * r * log 2)) := by
  let M := 2 * (2 * D) * (ℓ + 1)
  have hh := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show 0 ≤ (r : ℝ) * D by positivity)
  rw [lt_div_iff₀ (by positivity)] at hr
  have hr' : 320 * r * D < ℓ := by
    exact_mod_cast (show 320 * (r : ℝ) * D < ℓ by
      linarith only [hr, hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
        (Nat.cast_nonneg (α := ℝ) D)])
  have hl : 0 < ℓ := by omega
  have hrM : r ≤ M := by
    have ht := Nat.le_mul_of_pos_right (320 * r) hD
    exact le_trans (by omega : r ≤ ℓ + 1) (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨f, hf, hf₀, hf', hb⟩ := HammingFilter.exists_binomial_filter hrM
  let u := r + f.natDegree
  let m := ℓ - u
  have hu' : u ^ 2 ≤ 72 * r * D * ℓ := by
    refine hf.trans ?_
    unfold M
    linarith only [Nat.mul_le_mul_left (r * D) hl]
  have hu : u ≤ ℓ := by
    by_contra! he
    have h₁ : 72 * r * D ≤ ℓ :=
      (Nat.mul_le_mul_right D (Nat.mul_le_mul_right r (by decide : 72 ≤ 320))).trans hr'.le
    have h₂ : u ^ 2 ≤ ℓ ^ 2 := by rw [sq ℓ]; exact hu'.trans (Nat.mul_le_mul_right _ h₁)
    nlinarith
  have he : (ℓ : ℝ) = m + (u : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hu).symm
  obtain ⟨F⟩ := ExponentialFilter.exists_exp (d := m) (D := 2 * D) (by positivity)
  refine combine hf₀ hf'
    (fun _ hj _ => HammingFilter.binomial_filter_extrapolate (by positivity) hu hf' hb hj)
    F.origin (fun j hj _ => ⟨F.envelope j hj, F.nonpos j hj⟩) ?_ ?_
  · change u + _ ≤ ℓ
    have := F.degree
    unfold m at this
    omega
  · have hl' : 0 < (ℓ : ℝ) := by exact_mod_cast hl
    have h₂ : (u : ℝ) ^ 2 ≤ 72 * r * (D : ℝ) * ℓ := by exact_mod_cast hu'
    have hs : 2 * (u : ℝ) ≤ ℓ + 72 * r * (D : ℝ) := by
      apply (mul_le_mul_iff_left₀ hl').mp
      nlinarith only [h₂, sq_nonneg ((ℓ : ℝ) - u)]
    push_cast
    field_simp
    linarith only [he, hs, hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
      (Nat.cast_nonneg (α := ℝ) D)]

end ShellFilter

end Polynomial
