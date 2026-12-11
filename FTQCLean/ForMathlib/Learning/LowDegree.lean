/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.FriedgutJunta
import FTQCLean.ForMathlib.Combinatorics.BoundedDifferences

/-!
# The low-degree learning algorithm

**Setting.** Learn a `±1`-valued function `f` on the cube `{0,1}ⁿ` from `m` independent uniform
random examples `(xₖ, f(xₖ))`. The *low-degree algorithm* of Linial, Mansour and Nisan has two
steps.
1. Estimate every Fourier coefficient `f̂(S)` with `|S| ≤ d` by its empirical average
   `f̃(S) = (1/m) ∑ₖ f(xₖ) χ_S(xₖ)` (`LowDegree.est`).
2. Output `h = sgn ∑_{|S| ≤ d} f̃(S) χ_S` (`LowDegree.sgnHyp`).

**Theorem** (`LowDegree.low_degree`). Let `D` be the set of `S` with `|S| ≤ d`. Except with
probability at most `2|D| e^{-mγ²/8}`, the hypothesis disagrees with `f` on at most a
`∑_{|S| > d} f̂(S)² + |D| γ²` fraction of the cube.

**Proof.**
* The disagreement is at most `𝔼(f - p)²`, where `p` is the polynomial before rounding. By
  Parseval this equals the Fourier tail plus `∑_{S ∈ D} (f̃(S) - f̂(S))²`
  (`LowDegree.err_le`).
* Each estimate has bounded differences `2/m` in the samples, so by McDiarmid's inequality
  (`BoundedDifferences.tail_le`) it is `γ`-accurate except with probability `2 e^{-mγ²/8}`
  (`LowDegree.prob_bad`).
* Take a union bound over `D`.

**Corollary** (`LowDegree.low_degree_influence`). The tail is at most `I[f]/(d+1)`. So functions
of total influence at most `K` are learned to error `ε + |D|γ²` once `d + 1 ≥ K/ε`.

## References

* N. Linial, Y. Mansour and N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*, J. ACM 40 (1993).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §3.4.
-/

open Finset Real Bonami KKL DiscreteEntropy

namespace LowDegree

variable {n m : ℕ}

/-- The uniform distribution on the cube. -/
noncomputable def unif : (Fin n → Bool) → ℝ := fun _ => 1 / 2 ^ n

theorem unif_nonneg (x : Fin n → Bool) : 0 ≤ (unif x : ℝ) := by unfold unif; positivity

theorem sum_unif : ∑ x : Fin n → Bool, (unif x : ℝ) = 1 := by
  simp only [unif, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem abs_χ (y x : Fin n → Bool) : |χ y x| = 1 := by
  simp only [χ, abs_prod]
  exact prod_eq_one fun i _ => by split_ifs <;> norm_num

/-- The empirical Fourier coefficient from the samples `s`. -/
noncomputable def est (f : (Fin n → Bool) → ℝ) (s : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    ℝ := (∑ k, f (s k) * χ y (s k)) / m

/-- The low-degree polynomial built from the estimates. -/
noncomputable def hyp (f : (Fin n → Bool) → ℝ) (d : ℕ) (s : Fin m → Fin n → Bool)
    (x : Fin n → Bool) : ℝ :=
  ∑ y, (if wt y ≤ d then est f s y else 0) * χ y x

/-- The hypothesis: the sign of the low-degree polynomial. -/
noncomputable def sgnHyp (f : (Fin n → Bool) → ℝ) (d : ℕ) (s : Fin m → Fin n → Bool)
    (x : Fin n → Bool) : ℝ :=
  if 0 ≤ hyp f d s x then 1 else -1

theorem expect_est (hm : 0 < m) (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    ∑ s : Fin m → Fin n → Bool, iid unif s * est f s y = fhat f y := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [est, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [sum_iid_mul_one sum_unif _ (fun a => f a * χ y a), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hm', fhat]
  simp only [unif, one_div, ← mul_sum]
  rw [inv_mul_eq_div]

theorem bd_est {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (y : Fin n → Bool) :
    BoundedDifferences.BD (fun _ : Fin m => (2 : ℝ) / m) (fun s => est f s y) := by
  intro s s' k hk
  have hfx : ∀ x, |f x * χ y x| = 1 := fun x => by
    rw [abs_mul, abs_χ, mul_one]; rcases hf x with h | h <;> rw [h] <;> norm_num
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact k.elim0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [est, ← sub_div, abs_div, abs_of_pos hm']
  rw [div_le_div_iff_of_pos_right hm']
  have : ∑ j, f (s j) * χ y (s j) - ∑ j, f (s' j) * χ y (s' j) =
      f (s k) * χ y (s k) - f (s' k) * χ y (s' k) := by
    rw [← sum_sub_distrib, Fintype.sum_eq_single k]
    intro j hj
    rw [hk j hj, sub_self]
  rw [this]
  calc |f (s k) * χ y (s k) - f (s' k) * χ y (s' k)|
      ≤ |f (s k) * χ y (s k)| + |f (s' k) * χ y (s' k)| := abs_sub _ _
    _ = 2 := by rw [hfx, hfx]; norm_num

/-- **Each estimate is accurate**: `P(|f̃(S) - f̂(S)| ≥ γ) ≤ 2 e^{-mγ²/8}`. -/
theorem prob_bad {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    (y : Fin n → Bool) :
    ∑ s : Fin m → Fin n → Bool, iid unif s * (if γ ≤ |est f s y - fhat f y| then 1 else 0) ≤
      2 * exp (-(m * γ ^ 2 / 8)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : ∑ _k : Fin m, ((2 : ℝ) / m) ^ 2 = 4 / m := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hc0 : 0 < ∑ _k : Fin m, ((2 : ℝ) / m) ^ 2 := by rw [hc]; positivity
  have hexp : exp (-(γ ^ 2 / (2 * ∑ _k : Fin m, ((2 : ℝ) / m) ^ 2))) =
      exp (-(m * γ ^ 2 / 8)) := by
    rw [hc]; congr 2; field_simp; ring
  have h1 := BoundedDifferences.tail_le unif_nonneg sum_unif (bd_est hf y) hc0 hγ
  have h2 := BoundedDifferences.tail_le unif_nonneg sum_unif (f := fun s => -est f s y)
    (fun s s' k hk => by
      have := bd_est (m := m) hf y s s' k hk
      simp only at this ⊢
      rwa [neg_sub_neg, abs_sub_comm]) hc0 hγ
  rw [expect_est hm] at h1
  have hneg : ∑ s : Fin m → Fin n → Bool, iid unif s * -est f s y = -fhat f y := by
    simp only [mul_neg, sum_neg_distrib, expect_est hm]
  rw [hneg, hexp] at h2
  rw [hexp] at h1
  calc ∑ s, iid unif s * (if γ ≤ |est f s y - fhat f y| then 1 else 0)
      ≤ ∑ s, iid unif s * ((if γ ≤ est f s y - fhat f y then 1 else 0) +
          (if γ ≤ -est f s y - -fhat f y then 1 else 0)) := by
        refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg unif_nonneg s)
        split_ifs with h h1 h2 h2 <;> try norm_num
        rcases le_abs'.1 h with h3 | h3
        · exact h2 (by linarith)
        · exact h1 h3
    _ = (∑ s, iid unif s * (if γ ≤ est f s y - fhat f y then 1 else 0)) +
          ∑ s, iid unif s * (if γ ≤ -est f s y - -fhat f y then 1 else 0) := by
        simp only [mul_add, sum_add_distrib]
    _ ≤ exp (-(m * γ ^ 2 / 8)) + exp (-(m * γ ^ 2 / 8)) := add_le_add h1 h2
    _ = 2 * exp (-(m * γ ^ 2 / 8)) := by ring

/-- **Error decomposition**: the disagreement of the hypothesis with `f` is at most the Fourier
tail above degree `d` plus the squared estimation errors. -/
theorem err_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (d : ℕ) (s : Fin m → Fin n → Bool) :
    ((univ.filter fun x => f x ≠ sgnHyp f d s x).card : ℝ) ≤
      2 ^ n * ∑ y, (if wt y ≤ d then (est f s y - fhat f y) ^ 2 else fhat f y ^ 2) := by
  have hdis : ((univ.filter fun x => f x ≠ sgnHyp f d s x).card : ℝ) ≤
      ∑ x, (f x - hyp f d s x) ^ 2 := by
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    split_ifs with hne
    · push_cast
      simp only [sgnHyp] at hne
      rcases hf x with hx | hx <;> rw [hx] at hne ⊢ <;> split_ifs at hne with hh <;>
        first | exact absurd rfl hne | nlinarith
    · push_cast; positivity
  refine hdis.trans (le_of_eq ?_)
  rw [sum_sq_eq]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [fhat_sub, show fhat (hyp f d s) y = if wt y ≤ d then est f s y else 0 from fhat_expand _ y]
  split_ifs <;> ring

/-- **The low-degree algorithm** (Linial–Mansour–Nisan). With `D` the set of Fourier
coefficients of degree at most `d`, the hypothesis disagrees with `f` on more than a
`∑_{|S| > d} f̂(S)² + |D| γ²` fraction of the cube with probability at most
`2 |D| e^{-mγ²/8}` over the `m` uniform samples. -/
theorem low_degree {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (hm : 0 < m) (d : ℕ) {γ : ℝ}
    (hγ : 0 < γ) :
    ∑ s : Fin m → Fin n → Bool, iid unif s *
        (if 2 ^ n * (∑ y, (if wt y ≤ d then 0 else fhat f y ^ 2) +
            (univ.filter fun y : Fin n → Bool => wt y ≤ d).card * γ ^ 2) <
          ((univ.filter fun x => f x ≠ sgnHyp f d s x).card : ℝ) then 1 else 0) ≤
      2 * (univ.filter fun y : Fin n → Bool => wt y ≤ d).card * exp (-(m * γ ^ 2 / 8)) := by
  set D := univ.filter fun y : Fin n → Bool => wt y ≤ d
  have hpt : ∀ s : Fin m → Fin n → Bool,
      (if 2 ^ n * (∑ y, (if wt y ≤ d then 0 else fhat f y ^ 2) + D.card * γ ^ 2) <
          ((univ.filter fun x => f x ≠ sgnHyp f d s x).card : ℝ) then (1 : ℝ) else 0) ≤
        ∑ y ∈ D, (if γ ≤ |est f s y - fhat f y| then 1 else 0) := fun s => by
    split_ifs with hE
    · by_contra hlt
      push Not at hlt
      -- no estimate is bad
      have hgood : ∀ y ∈ D, |est f s y - fhat f y| < γ := fun y hy => by
        by_contra hb
        push Not at hb
        have := single_le_sum (f := fun y => if γ ≤ |est f s y - fhat f y| then (1 : ℝ) else 0)
          (fun y _ => by split_ifs <;> norm_num) hy
        simp only [hb, ↓reduceIte] at this
        linarith
      have hsplit : ∑ y, (if wt y ≤ d then (est f s y - fhat f y) ^ 2 else fhat f y ^ 2) ≤
          ∑ y, (if wt y ≤ d then 0 else fhat f y ^ 2) + D.card * γ ^ 2 := by
        have : ∑ y, (if wt y ≤ d then (est f s y - fhat f y) ^ 2 else fhat f y ^ 2) =
            ∑ y, (if wt y ≤ d then 0 else fhat f y ^ 2) + ∑ y ∈ D, (est f s y - fhat f y) ^ 2 := by
          rw [sum_filter, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [this]
        have : ∑ y ∈ D, (est f s y - fhat f y) ^ 2 ≤ ∑ _y ∈ D, γ ^ 2 :=
          sum_le_sum fun y hy => by
            have := hgood y hy
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) this.le 2
        simp only [sum_const, nsmul_eq_mul] at this
        linarith
      have := err_le hf d s
      have : (2 : ℝ) ^ n * ∑ y, (if wt y ≤ d then (est f s y - fhat f y) ^ 2 else fhat f y ^ 2) ≤
          2 ^ n * (∑ y, (if wt y ≤ d then 0 else fhat f y ^ 2) + D.card * γ ^ 2) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
      linarith
    · exact sum_nonneg fun y _ => by split_ifs <;> norm_num
  calc _ ≤ ∑ s : Fin m → Fin n → Bool, iid unif s *
        ∑ y ∈ D, (if γ ≤ |est f s y - fhat f y| then (1 : ℝ) else 0) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (iid_nonneg unif_nonneg s)
    _ = ∑ y ∈ D, ∑ s : Fin m → Fin n → Bool,
          iid unif s * (if γ ≤ |est f s y - fhat f y| then 1 else 0) := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ _y ∈ D, 2 * exp (-(m * γ ^ 2 / 8)) := sum_le_sum fun y _ => prob_bad hf hm hγ y
    _ = 2 * D.card * exp (-(m * γ ^ 2 / 8)) := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- The Fourier tail above degree `d` is at most `I[f]/(d+1)`. -/
theorem tail_le_totalInf (f : (Fin n → Bool) → ℝ) (d : ℕ) :
    ∑ y, (if wt y ≤ d then 0 else fhat f y ^ 2) ≤ totalInf f / (d + 1) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  rw [totalInf_eq, sum_div]
  refine sum_le_sum fun y _ => ?_
  split_ifs with h
  · have := sq_nonneg (fhat f y); positivity
  · have : (d : ℝ) + 1 ≤ wt y := by exact_mod_cast not_le.1 h
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (fhat f y)]

/-- **Learning functions of low total influence**: if `I[f] ≤ K`, the low-degree algorithm
errs on more than a `K/(d+1) + |D|γ²` fraction of the cube with probability at most
`2|D| e^{-mγ²/8}`. -/
theorem low_degree_influence {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (hm : 0 < m) (d : ℕ)
    {γ K : ℝ} (hγ : 0 < γ) (hK : totalInf f ≤ K) :
    ∑ s : Fin m → Fin n → Bool, iid unif s *
        (if 2 ^ n * (K / (d + 1) + (univ.filter fun y : Fin n → Bool => wt y ≤ d).card * γ ^ 2) <
          ((univ.filter fun x => f x ≠ sgnHyp f d s x).card : ℝ) then 1 else 0) ≤
      2 * (univ.filter fun y : Fin n → Bool => wt y ≤ d).card * exp (-(m * γ ^ 2 / 8)) := by
  refine le_trans (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
    (iid_nonneg unif_nonneg s)) (low_degree hf hm d hγ)
  have htail : ∑ y, (if wt y ≤ d then 0 else fhat f y ^ 2) ≤ K / (d + 1) :=
    (tail_le_totalInf f d).trans (div_le_div_of_nonneg_right hK (by positivity))
  split_ifs with h1 h2 h2 <;> try norm_num
  exact h2 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h1)

end LowDegree
