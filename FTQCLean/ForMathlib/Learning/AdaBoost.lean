/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# AdaBoost drives the training error down exponentially

Training examples are indexed by a finite type `ι`, with labels `yᵢ ∈ {±1}`. In round `t`,
AdaBoost holds a distribution `Dₜ` on the examples. It receives a weak hypothesis `hₜ` with values
in `{±1}` and weighted error `εₜ = Dₜ(hₜ ≠ y)`, sets `αₜ = ½ log((1 - εₜ)/εₜ)`, and reweights
`Dₜ₊₁(i) ∝ Dₜ(i) exp(-αₜ yᵢ hₜ(i))` with normalizer `Zₜ`. The final classifier is the sign of
`F_T = ∑_{t<T} αₜ hₜ`.

**Theorem** (`AdaBoost.trainErr_le`, Freund–Schapire 1997). The training error satisfies
`#{i : yᵢ F_T(i) ≤ 0} / m ≤ ∏_{t<T} Zₜ`, and `Zₜ = 2 √(εₜ (1 - εₜ))` (`AdaBoost.Z_eq`). If
every weak hypothesis has edge `εₜ ≤ ½ - γₜ`, the training error is at most
`exp(-2 ∑ₜ γₜ²)` (`AdaBoost.trainErr_le_exp`).

**Proof.** Unrolling the update gives `D_T(i) = exp(-yᵢ F_T(i)) / (m ∏ₜ Zₜ)`. Summing over `i`
gives `∑ᵢ exp(-yᵢ F_T(i)) = m ∏ₜ Zₜ`, and `1[yF ≤ 0] ≤ exp(-yF)`. For the normalizer,
`Zₜ = (1 - εₜ) e^{-αₜ} + εₜ e^{αₜ}`, which is minimized at the chosen `αₜ`.

## References

* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and
  an application to boosting*, J. Comput. System Sci. 55 (1997).
* R. E. Schapire and Y. Freund, *Boosting: Foundations and Algorithms*, Theorem 3.1.
-/

open Finset Real

namespace AdaBoost

variable {ι : Type*} [Fintype ι] (y : ι → ℝ) (h : ℕ → ι → ℝ)

/-- The weighted error `ε = D(h ≠ y) = ∑ᵢ D(i) (1 - yᵢ h(i)) / 2`. -/
noncomputable def err (d : ι → ℝ) (t : ℕ) : ℝ := ∑ i, d i * ((1 - y i * h t i) / 2)

/-- The step size `α = ½ log((1 - ε)/ε)`. -/
noncomputable def alpha (d : ι → ℝ) (t : ℕ) : ℝ := log ((1 - err y h d t) / err y h d t) / 2

/-- The normalizer `Z = ∑ᵢ D(i) exp(-α yᵢ h(i))`. -/
noncomputable def Z (d : ι → ℝ) (t : ℕ) : ℝ := ∑ i, d i * exp (-alpha y h d t * (y i * h t i))

/-- The AdaBoost distributions. -/
noncomputable def D : ℕ → ι → ℝ
  | 0 => fun _ => 1 / Fintype.card ι
  | t + 1 => fun i => D t i * exp (-alpha y h (D t) t * (y i * h t i)) / Z y h (D t) t

/-- The combined score `F_T = ∑_{t<T} αₜ hₜ`. -/
noncomputable def F (T : ℕ) (i : ι) : ℝ := ∑ t ∈ range T, alpha y h (D y h t) t * h t i

/-- The training error of `sign F_T`. -/
noncomputable def trainErr (T : ℕ) : ℝ :=
  haveI := Classical.decPred fun i : ι => y i * F y h T i ≤ 0
  #(univ.filter fun i => y i * F y h T i ≤ 0) / Fintype.card ι

variable {y h}

theorem D_pos [Nonempty ι] (T : ℕ) : (∀ i, 0 < D y h T i) ∧ ∑ i, D y h T i = 1 := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction T with
  | zero =>
    refine ⟨fun _ => by simp only [D]; positivity, ?_⟩
    simp only [D, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  | succ T ih =>
    have hZ : 0 < Z y h (D y h T) T :=
      sum_pos (fun i _ => mul_pos (ih.1 i) (exp_pos _)) univ_nonempty
    refine ⟨fun i => div_pos (mul_pos (ih.1 i) (exp_pos _)) hZ, ?_⟩
    simp only [D, ← sum_div]
    exact div_self hZ.ne'

/-- Unrolling: `D_T(i) = exp(-yᵢ F_T(i)) / (m ∏_{t<T} Zₜ)`. -/
theorem D_eq (T : ℕ) (i : ι) :
    D y h T i = exp (-(y i * F y h T i)) /
      (Fintype.card ι * ∏ t ∈ range T, Z y h (D y h t) t) := by
  induction T with
  | zero => simp [D, F]
  | succ T ih =>
    simp only [D]
    rw [ih, prod_range_succ, show F y h (T + 1) i = F y h T i + alpha y h (D y h T) T * h T i by
      simp only [F, sum_range_succ]]
    rw [div_mul_eq_mul_div, div_div, ← exp_add, mul_assoc]
    congr 2
    ring

theorem sum_exp_eq [Nonempty ι] (T : ℕ) :
    ∑ i, exp (-(y i * F y h T i)) = Fintype.card ι * ∏ t ∈ range T, Z y h (D y h t) t := by
  have hs := (D_pos (y := y) (h := h) T).2
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hprod : 0 < ∏ t ∈ range T, Z y h (D y h t) t :=
    prod_pos fun t _ => sum_pos (fun i _ => mul_pos ((D_pos t).1 i) (exp_pos _)) univ_nonempty
  simp only [D_eq, ← sum_div] at hs
  rwa [div_eq_one_iff_eq (mul_pos hc hprod).ne'] at hs

/-- **Training error bound**: `#{i : yᵢ F_T(i) ≤ 0} / m ≤ ∏_{t<T} Zₜ`. -/
theorem trainErr_le [Nonempty ι] (T : ℕ) :
    trainErr y h T ≤ ∏ t ∈ range T, Z y h (D y h t) t := by
  classical
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [trainErr, div_le_iff₀ hc, mul_comm, ← sum_exp_eq]
  convert (show (#(univ.filter fun i => y i * F y h T i ≤ 0) : ℝ) ≤
      ∑ i, exp (-(y i * F y h T i)) by
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · simpa using one_le_exp (neg_nonneg.2 hi)
    · simpa using (exp_pos _).le)

/-- `exp(-α s) = ((1 + s)/2) e^{-α} + ((1 - s)/2) e^{α}` for `s = ±1`. -/
theorem exp_neg_mul_sign {s : ℝ} (hs : s ^ 2 = 1) (a : ℝ) :
    exp (-a * s) = (1 + s) / 2 * exp (-a) + (1 - s) / 2 * exp a := by
  have : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  rcases this with rfl | rfl <;> norm_num

/-- `Z = (1 - ε) e^{-α} + ε e^{α}`. -/
theorem Z_eq_aux (hy : ∀ i, y i ^ 2 = 1) (hh : ∀ t i, h t i ^ 2 = 1) {d : ι → ℝ}
    (hd : ∑ i, d i = 1) (t : ℕ) :
    Z y h d t = (1 - err y h d t) * exp (-alpha y h d t) + err y h d t * exp (alpha y h d t) := by
  have hs : ∀ i, (y i * h t i) ^ 2 = 1 := fun i => by rw [mul_pow, hy, hh, one_mul]
  have he : 1 - err y h d t = ∑ i, d i * ((1 + y i * h t i) / 2) := by
    rw [show (1 : ℝ) - err y h d t = ∑ i, d i - err y h d t by rw [hd], err,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [Z, he, err, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [exp_neg_mul_sign (hs i)]
  ring

/-- **The AdaBoost normalizer**: `Z = 2 √(ε (1 - ε))`. -/
theorem Z_eq (hy : ∀ i, y i ^ 2 = 1) (hh : ∀ t i, h t i ^ 2 = 1) {d : ι → ℝ}
    (hd : ∑ i, d i = 1) (t : ℕ) (he0 : 0 < err y h d t) (he1 : err y h d t < 1) :
    Z y h d t = 2 * √(err y h d t * (1 - err y h d t)) := by
  set ε := err y h d t
  rw [Z_eq_aux hy hh hd t]
  set A := exp (alpha y h d t)
  have hA : 0 < A := exp_pos _
  have hr : 0 < (1 - ε) / ε := div_pos (by linarith) he0
  have hA2 : A ^ 2 = (1 - ε) / ε := by
    rw [← exp_natCast_mul, alpha]
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero), exp_log hr]
  have hinv : exp (-alpha y h d t) = A⁻¹ := by rw [exp_neg]
  rw [hinv]
  have hlhs : 0 ≤ (1 - ε) * A⁻¹ + ε * A := by
    have := inv_pos.2 hA
    nlinarith
  rw [← sqrt_sq hlhs, show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq (by norm_num)],
    ← sqrt_mul (by norm_num)]
  congr 1
  field_simp
  rw [hA2]
  field_simp
  ring

/-- **AdaBoost with edges**: if `0 < εₜ ≤ ½ - γₜ` in every round, then the training error is
at most `exp(-2 ∑_{t<T} γₜ²)`. -/
theorem trainErr_le_exp [Nonempty ι] (hy : ∀ i, y i ^ 2 = 1) (hh : ∀ t i, h t i ^ 2 = 1)
    {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (he0 : ∀ t, 0 < err y h (D y h t) t)
    (he : ∀ t, err y h (D y h t) t ≤ 1 / 2 - γ t) (T : ℕ) :
    trainErr y h T ≤ exp (-2 * ∑ t ∈ range T, γ t ^ 2) := by
  refine (trainErr_le T).trans ?_
  rw [mul_sum, exp_sum]
  refine prod_le_prod₀ (fun t _ => (sum_pos (fun i _ => mul_pos ((D_pos t).1 i) (exp_pos _))
    univ_nonempty).le) fun t _ => ?_
  have h1 : err y h (D y h t) t < 1 := by linarith [he t, hγ0 t]
  rw [Z_eq hy hh (D_pos t).2 t (he0 t) h1]
  set ε := err y h (D y h t) t
  -- `4 ε (1 - ε) = 1 - 4 (½ - ε)² ≤ 1 - 4 γ² ≤ exp(-4 γ²)`
  have hq : 4 * (ε * (1 - ε)) ≤ exp (-2 * γ t ^ 2) ^ 2 := by
    rw [← exp_natCast_mul]
    have hg : γ t ≤ 1 / 2 - ε := by linarith [he t]
    have hg2 : γ t ^ 2 ≤ (1 / 2 - ε) ^ 2 := pow_le_pow_left₀ (hγ0 t) hg 2
    have := add_one_le_exp (-(4 * γ t ^ 2))
    push_cast
    rw [show (2 : ℝ) * (-2 * γ t ^ 2) = -(4 * γ t ^ 2) by ring]
    have hid : 4 * (ε * (1 - ε)) = 1 - 4 * (1 / 2 - ε) ^ 2 := by ring
    linarith
  have h0 : 0 ≤ ε * (1 - ε) := mul_nonneg (he0 t).le (by linarith)
  calc 2 * √(ε * (1 - ε)) = √(4 * (ε * (1 - ε))) := by
        have h4 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
          exact sqrt_sq (by norm_num)
        rw [sqrt_mul' _ h0, h4]
    _ ≤ √(exp (-2 * γ t ^ 2) ^ 2) := sqrt_le_sqrt hq
    _ = exp (-2 * γ t ^ 2) := sqrt_sq (exp_pos _).le

end AdaBoost
