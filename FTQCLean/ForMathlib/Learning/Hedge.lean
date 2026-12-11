/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# Prediction with expert advice: the Hedge algorithm

At each round `t` there are `N` experts with losses `ℓₜ(i) ∈ [0, 1]`. Hedge, also called
exponential weights or multiplicative weights, plays the mixture `pₜ(i) ∝ exp(-η Lₜ(i))`, where
`Lₜ(i) = ∑_{s<t} ℓₛ(i)` is the cumulative loss of expert `i`. It suffers the expected loss
`∑ₜ ⟪pₜ, ℓₜ⟫`.

**Theorem** (`Hedge.loss_le`, Littlestone–Warmuth 1994, Freund–Schapire 1997). For every
expert `i` and `η ≥ 0`, `(1 - e^{-η}) · Alg_T ≤ η L_T(i) + log N`.

**Corollary** (`Hedge.regret_le`). For `0 < η ≤ 1`, `Alg_T ≤ L_T(i) + η T + log N / η`. With
`η = √(log N / T)` the regret is at most `2 √(T log N)` (`Hedge.regret_le_sqrt`).

**Proof.** Let `W_t = ∑ᵢ exp(-η L_t(i))`. Convexity gives `e^{-η x} ≤ 1 - (1 - e^{-η}) x`
on `[0, 1]`, so `W_{t+1} ≤ W_t (1 - (1 - e^{-η}) ⟪pₜ, ℓₜ⟫) ≤ W_t exp(-(1 - e^{-η}) ⟪pₜ, ℓₜ⟫)`.
Hence `exp(-η L_T(i)) ≤ W_T ≤ N exp(-(1 - e^{-η}) Alg_T)`. Take logarithms.

## References

* N. Littlestone and M. K. Warmuth, *The weighted majority algorithm*, Inform. and Comput.
  108 (1994).
* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and
  an application to boosting*, J. Comput. System Sci. 55 (1997).
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Theorem 2.2.
-/

open Finset Real

namespace Hedge

variable {ι : Type*} [Fintype ι] (η : ℝ) (ℓ : ℕ → ι → ℝ)

/-- The cumulative loss `L_t(i) = ∑_{s<t} ℓₛ(i)`. -/
def cum (t : ℕ) (i : ι) : ℝ := ∑ s ∈ range t, ℓ s i

/-- The unnormalized weight `exp(-η L_t(i))`. -/
noncomputable def wt (t : ℕ) (i : ι) : ℝ := exp (-η * cum ℓ t i)

/-- The total weight `W_t`. -/
noncomputable def tot (t : ℕ) : ℝ := ∑ i, wt η ℓ t i

/-- The Hedge distribution `p_t(i) = exp(-η L_t(i)) / W_t`. -/
noncomputable def prob (t : ℕ) (i : ι) : ℝ := wt η ℓ t i / tot η ℓ t

/-- The expected loss of Hedge in round `t`. -/
noncomputable def roundLoss (t : ℕ) : ℝ := ∑ i, prob η ℓ t i * ℓ t i

/-- The total expected loss of Hedge over `T` rounds. -/
noncomputable def alg (T : ℕ) : ℝ := ∑ t ∈ range T, roundLoss η ℓ t

variable {η ℓ}

theorem tot_pos [Nonempty ι] (t : ℕ) : 0 < tot η ℓ t :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

omit [Fintype ι] in
theorem wt_succ (t : ℕ) (i : ι) : wt η ℓ (t + 1) i = wt η ℓ t i * exp (-η * ℓ t i) := by
  simp only [wt, cum, sum_range_succ, mul_add, exp_add]

theorem sum_prob [Nonempty ι] (t : ℕ) : ∑ i, prob η ℓ t i = 1 := by
  simp only [prob, ← sum_div]
  exact div_self (tot_pos t).ne'

theorem roundLoss_nonneg (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (t : ℕ) :
    0 ≤ roundLoss η ℓ t :=
  sum_nonneg fun i _ => mul_nonneg (div_nonneg (exp_pos _).le
    (sum_nonneg fun _ _ => (exp_pos _).le)) (hℓ t i).1

theorem roundLoss_le_one [Nonempty ι] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (t : ℕ) :
    roundLoss η ℓ t ≤ 1 := by
  calc roundLoss η ℓ t ≤ ∑ i, prob η ℓ t i * 1 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hℓ t i).2
          (div_nonneg (exp_pos _).le (tot_pos t).le)
    _ = 1 := by simp [sum_prob]

/-- Convexity of `exp`: `e^{-η x} ≤ 1 - (1 - e^{-η}) x` for `x ∈ [0, 1]`. -/
theorem exp_neg_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp (-η * x) ≤ 1 - (1 - exp (-η)) * x := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-η)) (sub_nonneg.2 hx1) hx0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  calc exp (-η * x) = exp (x * -η) := by ring_nf
    _ ≤ 1 - x + x * exp (-η) := h
    _ = 1 - (1 - exp (-η)) * x := by ring

theorem tot_succ_le [Nonempty ι] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (t : ℕ) :
    tot η ℓ (t + 1) ≤ tot η ℓ t * exp (-(1 - exp (-η)) * roundLoss η ℓ t) := by
  have hW := tot_pos (η := η) (ℓ := ℓ) t
  calc tot η ℓ (t + 1) = ∑ i, wt η ℓ t i * exp (-η * ℓ t i) := by simp only [tot, wt_succ]
    _ ≤ ∑ i, wt η ℓ t i * (1 - (1 - exp (-η)) * ℓ t i) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (exp_neg_mul_le (hℓ t i).1 (hℓ t i).2) (exp_pos _).le
    _ = tot η ℓ t * (1 - (1 - exp (-η)) * roundLoss η ℓ t) := by
        have hr : tot η ℓ t * roundLoss η ℓ t = ∑ i, wt η ℓ t i * ℓ t i := by
          rw [roundLoss, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [prob]
          field_simp
        have hr' : tot η ℓ t * (1 - (1 - exp (-η)) * roundLoss η ℓ t) =
            tot η ℓ t - (1 - exp (-η)) * ∑ i, wt η ℓ t i * ℓ t i := by
          rw [← hr]; ring
        rw [hr']
        simp only [mul_sub, mul_one, sum_sub_distrib, mul_sum, tot]
        congr 1
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ tot η ℓ t * exp (-(1 - exp (-η)) * roundLoss η ℓ t) := by
        refine mul_le_mul_of_nonneg_left ?_ hW.le
        linarith [add_one_le_exp (-(1 - exp (-η)) * roundLoss η ℓ t)]

theorem tot_le [Nonempty ι] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (T : ℕ) :
    tot η ℓ T ≤ Fintype.card ι * exp (-(1 - exp (-η)) * alg η ℓ T) := by
  induction T with
  | zero => simp [tot, wt, cum, alg]
  | succ T ih =>
    calc tot η ℓ (T + 1) ≤ tot η ℓ T * exp (-(1 - exp (-η)) * roundLoss η ℓ T) :=
          tot_succ_le hℓ T
      _ ≤ Fintype.card ι * exp (-(1 - exp (-η)) * alg η ℓ T) *
            exp (-(1 - exp (-η)) * roundLoss η ℓ T) :=
          mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = Fintype.card ι * exp (-(1 - exp (-η)) * alg η ℓ (T + 1)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          simp only [alg, sum_range_succ]
          ring

/-- **The Hedge loss bound**: `(1 - e^{-η}) Alg_T ≤ η L_T(i) + log N`. -/
theorem loss_le [Nonempty ι] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (T : ℕ) (i : ι) :
    (1 - exp (-η)) * alg η ℓ T ≤ η * cum ℓ T i + log (Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : wt η ℓ T i ≤ tot η ℓ T :=
    single_le_sum (f := wt η ℓ T) (fun _ _ => (exp_pos _).le) (mem_univ i)
  have h2 := h1.trans (tot_le hℓ T)
  have h3 := log_le_log (exp_pos _) h2
  rw [log_mul hN.ne' (exp_pos _).ne'] at h3
  simp only [log_exp] at h3
  linarith

theorem one_sub_exp_neg_ge {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η - η ^ 2 ≤ 1 - exp (-η) := by
  have h := abs_exp_sub_one_sub_id_le (x := -η) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  rw [neg_sq] at h
  linarith [(abs_le.1 h).2]

/-- **The Hedge regret bound**: for `0 < η ≤ 1`, `Alg_T ≤ L_T(i) + η T + log N / η`. -/
theorem regret_le [Nonempty ι] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (h0 : 0 < η) (h1 : η ≤ 1)
    (T : ℕ) (i : ι) : alg η ℓ T ≤ cum ℓ T i + η * T + log (Fintype.card ι) / η := by
  have hA0 : 0 ≤ alg η ℓ T := sum_nonneg fun t _ => roundLoss_nonneg hℓ t
  have hAT : alg η ℓ T ≤ T := by
    calc alg η ℓ T ≤ ∑ _t ∈ range T, (1 : ℝ) := sum_le_sum fun t _ => roundLoss_le_one hℓ t
      _ = T := by simp
  have hL := loss_le (η := η) hℓ T i
  have hc := one_sub_exp_neg_ge h0.le h1
  have h2 : (η - η ^ 2) * alg η ℓ T ≤ η * cum ℓ T i + log (Fintype.card ι) :=
    (mul_le_mul_of_nonneg_right hc hA0).trans hL
  have h3 : η * alg η ℓ T ≤ η * (cum ℓ T i + η * T + log (Fintype.card ι) / η) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ h0.ne']
    nlinarith
  exact le_of_mul_le_mul_left h3 h0

/-- **Tuned Hedge**: with `η = √(log N / T)` (and `log N ≤ T`), the regret against every expert
is at most `2 √(T log N)`. -/
theorem regret_le_sqrt [Nonempty ι] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1)
    (hN : 1 < Fintype.card ι) {T : ℕ} (hT : log (Fintype.card ι) ≤ T) (i : ι) :
    alg (√(log (Fintype.card ι) / T)) ℓ T ≤
      cum ℓ T i + 2 * √(T * log (Fintype.card ι)) := by
  set a := log (Fintype.card ι)
  have ha : 0 < a := log_pos (by exact_mod_cast hN)
  have hT0 : (0 : ℝ) < T := ha.trans_le hT
  set s := √(T * a)
  have hs : 0 < s := sqrt_pos.2 (mul_pos hT0 ha)
  have hss : s ^ 2 = T * a := sq_sqrt (mul_pos hT0 ha).le
  have hη : √(a / T) = s / T := by
    rw [eq_div_iff hT0.ne']
    calc √(a / T) * T = √(a / T) * √(T ^ 2) := by rw [sqrt_sq hT0.le]
      _ = √(a / T * T ^ 2) := (sqrt_mul (div_pos ha hT0).le _).symm
      _ = s := by congr 1; field_simp
  have hη0 : 0 < √(a / T) := sqrt_pos.2 (div_pos ha hT0)
  have hη1 : √(a / T) ≤ 1 := sqrt_le_one.2 ((div_le_one hT0).2 hT)
  refine (regret_le hℓ hη0 hη1 T i).trans (le_of_eq ?_)
  rw [hη]
  field_simp
  nlinarith [hss]

end Hedge
