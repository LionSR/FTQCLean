/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib

/-!
# Concatenated error-detecting Bell-pair distillation

Formalization of the finite and analytic content of arXiv:2408.15936 (*Fast quantum
interconnects and constant-rate entanglement distillation*), §§ *Entanglement Distillation*,
*Constant Overhead*, and App. *BDSW-2EPP* and *Miscellaneous Bounds*.

## Main statements

* `BellDistillation.inv_one_sub_pow_le_exp` (Lemma `lemma:1mx-bound`),
  `inv_one_sub_pow_le_linear` (Lemma `lemma:1mx-linear-bound`),
  `exp_sub_one_sub_le` (Lemma `lemma:expm1mx-quadratic`),
  `error_recurrence` (Lemma `lemma:error-recurrence`),
  `prod_rpow_le` (Lemma `lemma:error-recurrence-product`, for every real `c`).
* `BellDistillation.probAtLeastTwo_eq`, `probAtLeastTwo_div_le` (Prop.
  `prop:ed-distillation-error-rate`): for `n` independent errors of rate `p`,
  `Pr(|E| ≥ 2) / Pr(|E| = 0) ≤ (n p / (1 - p))²` when `p < 1/(2n)`, `n ≥ 4`.
* `BellDistillation.expectedAttempts_eq`, `attemptTail_eq` (Lemma `prop:retry-count`, mean and
  tail of the attempt count) and `attemptCount_tail_counterexample`: the printed tail bound
  fails; `attemptTail_le` is the corrected statement.
* `BellDistillation.ed_overhead_le` (Prop. `prop:ed-overhead`).
* `BellDistillation.TwoEPP` (App. *BDSW-2EPP*): the sixteen-event table of Prop. `prop:2-epp`,
  the output Pauli channel, and `TwoEPP.errorSum_lt`: the output error rate is smaller.
* `BellDistillation.levelError_le` (Thm. `thm:constant-overhead`, property 1):
  `p_ℓ ≤ (544 p)^{2^ℓ}/34` and `p_ℓ ≤ 1/(8(ℓ+1)²)`.
* `BellDistillation.memory_le` (Thm. `thm:constant-overhead`, property 3, the count
  `M_ℓ ≤ ℓ 4^ℓ (ℓ!)²`).

**Scope restriction (protocol level):** the quantum protocol of Def. `defn:ed-distillation`
is not modelled; its probabilistic content enters as follows. In
`probAtLeastTwo_div_le` the rows are independent and the output can be wrong only if at least
two rows carry an error, as in the proof of Prop. `prop:ed-distillation-error-rate`. In
`levelError_le` the per-level bound `p_ℓ ≤ Pr(|E| ≥ 2)/Pr(|E| = 0)` for `n_ℓ = (2ℓ)²` rows of
error rate `p_{ℓ-1}` is the hypothesis (the proof of property 1 applies
Prop. `prop:ed-distillation-error-rate` at every level). Property 2 (`E[K/N] ≥ 1/3`, a numerical
evaluation of an infinite product) and the stochastic-dominance lemmas of App. A are not
formalized. **Local fix (attempt-count tail):** Lemma `prop:retry-count` claims that the attempt
count exceeds `log(1/ε)/log(1/p_fail)` with probability at most `ε`; this is false
(`attemptCount_tail_counterexample`, `p_fail = 1/2`, `ε = 3/10`), the bound holds for the event
`T ≥ log(1/ε)/log(1/p_fail) + 1` (`attemptTail_le`). Prop. `prop:2-epp` claims a strict decrease
of the error rate for every `p_X + p_Y + p_Z < 1/2`; at `p_X = p_Y = p_Z = 0` the rate stays `0`,
so the strict form needs a nonzero rate (`TwoEPP.errorSum_lt`). Documented in
`docs/paper-gaps/bell_distillation_scope.tex`.
-/

open Finset Real

namespace BellDistillation

/-! ## Miscellaneous bounds (App. *Miscellaneous Bounds*) -/

/-- **Lemma `lemma:1mx-bound`** (arXiv:2408.15936): `(1 - x)^{-n} ≤ exp (n x / (1 - x))` for
`x < 1` (the source states it for `x ∈ (0, 1)`). -/
theorem inv_one_sub_pow_le_exp (n : ℕ) {x : ℝ} (hx1 : x < 1) :
    ((1 - x) ^ n)⁻¹ ≤ exp (n * (x / (1 - x))) := by
  have h1 : 0 < 1 - x := by linarith
  have hbase : (1 - x)⁻¹ ≤ exp (x / (1 - x)) := by
    have : (1 - x)⁻¹ = x / (1 - x) + 1 := by field_simp; ring
    rw [this]
    exact add_one_le_exp _
  rw [← inv_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (inv_nonneg.2 h1.le) hbase n

/-- `exp (4/3) ≤ 4`, used in `lemma:1mx-linear-bound`. -/
theorem exp_four_thirds_le : exp (4 / 3) ≤ 4 := by
  have h3 : exp (4 / 3) ^ 3 = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h4 : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos : 0 < exp 1 := exp_pos 1
  have : exp 4 < 4 ^ 3 := by
    rw [h4]
    calc exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
      _ < 4 ^ 3 := by norm_num
  by_contra hlt
  rw [not_le] at hlt
  have : (4 : ℝ) ^ 3 < exp (4 / 3) ^ 3 := by gcongr
  linarith

/-- `(1 - 1/n)^{-n} ≤ 4` for `n ≥ 4` (the source uses `≤ 256/81`). -/
theorem inv_one_sub_inv_pow_le {n : ℕ} (hn : 4 ≤ n) :
    ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ 4 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hx1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one hnpos]; linarith
  refine (inv_one_sub_pow_le_exp n hx1).trans (le_trans ?_ exp_four_thirds_le)
  apply exp_le_exp.2
  have hsub : 1 - 1 / (n : ℝ) = (n - 1) / n := by field_simp
  rw [hsub, div_div_div_cancel_right₀ hnpos.ne', mul_one_div, div_le_div_iff₀ (by linarith)
    (by norm_num)]
  linarith

/-- **Lemma `lemma:1mx-linear-bound`** (arXiv:2408.15936): `(1 - x)^{-n} ≤ 3 n x + 1` for
`x ∈ [0, 1/n]` and `n ≥ 4` (the source states it on the open interval `(0, 1/n)`). The proof is the
source's convexity argument, with `(1 - 1/n)^{-n} ≤ 4`. -/
theorem inv_one_sub_pow_le_linear {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / n) : ((1 - x) ^ n)⁻¹ ≤ 3 * n * x + 1 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set b : ℝ := n * x with hb
  have hb0 : 0 ≤ b := mul_nonneg hnpos.le hx0
  have hb1 : b ≤ 1 := by
    rw [hb]; calc (n : ℝ) * x ≤ n * (1 / n) := by gcongr
      _ = 1 := by field_simp
  have hmem : (1 - 1 / (n : ℝ)) ∈ Set.Ioi (0 : ℝ) := by
    show (0 : ℝ) < 1 - 1 / n
    rw [sub_pos, div_lt_one hnpos]; linarith
  have hconv := (convexOn_zpow (𝕜 := ℝ) (-(n : ℤ))).2 (show (1 : ℝ) ∈ Set.Ioi 0 by simp) hmem
    (show (0 : ℝ) ≤ 1 - b by linarith) hb0 (by ring)
  have hpt : 1 - b + b * (1 - 1 / (n : ℝ)) = 1 - x := by
    simp only [hb]; field_simp; ring
  simp only [smul_eq_mul, mul_one, zpow_neg, zpow_natCast] at hconv
  rw [hpt] at hconv
  refine hconv.trans ?_
  have h4 := inv_one_sub_inv_pow_le hn
  rw [one_pow, inv_one, mul_one]
  have : b * ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ b * 4 := mul_le_mul_of_nonneg_left h4 hb0
  rw [hb] at this ⊢
  linarith

/-- **Lemma `lemma:expm1mx-quadratic`** (arXiv:2408.15936): `e^x - 1 - x ≤ (e - 2) x²` for
`x ∈ [0, 1]`, by comparing the exponential series termwise. -/
theorem exp_sub_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp x - 1 - x ≤ (exp 1 - 2) * x ^ 2 := by
  have hs : ∀ y : ℝ, HasSum (fun k : ℕ => y ^ k / (k.factorial : ℝ)) (exp y) := by
    intro y
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  -- the comparison series `c k = x^2 / k!` for `k ≥ 2`, `1` and `x` for `k = 0, 1`
  set c : ℕ → ℝ := fun k => x ^ 2 * (1 ^ k / (k.factorial : ℝ)) +
    (if k = 0 then 1 - x ^ 2 else 0) + (if k = 1 then x - x ^ 2 else 0) with hc
  have hcs : HasSum c (x ^ 2 * exp 1 + (1 - x ^ 2) + (x - x ^ 2)) :=
    (((hs 1).mul_left (x ^ 2)).add (hasSum_ite_eq 0 (1 - x ^ 2))).add
      (hasSum_ite_eq 1 (x - x ^ 2))
  have hle : ∀ k, x ^ k / (k.factorial : ℝ) ≤ c k := by
    intro k
    rcases k with _ | _ | k
    · simp [hc]
    · simp [hc]
    · simp only [hc, one_pow]
      simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
      have hf : (0 : ℝ) < ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      rw [mul_one_div, div_le_div_iff_of_pos_right hf]
      calc x ^ (k + 2) = x ^ k * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := by gcongr; exact pow_le_one₀ hx0 hx1
        _ = x ^ 2 := one_mul _
  have := hasSum_le hle (hs x) hcs
  nlinarith
