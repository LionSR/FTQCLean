/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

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
* `BellDistillation.overhead_le_three`, `BellDistillation.yield_ge_one_third`
  (Thm. `thm:constant-overhead`, property 2): the expected overhead product
  `∏_{j < ℓ} (3 n_{j+1} p_j + 1) · n_{j+1}/(n_{j+1} - 2)` is at most `3`, so the expected yield
  is at least `1/3`, uniformly in `ℓ`.
* `BellDistillation.memory_le` (Thm. `thm:constant-overhead`, property 3, the count
  `M_ℓ ≤ ℓ 4^ℓ (ℓ!)²`).

**Scope restriction (protocol level):** the quantum protocol of Def. `defn:ed-distillation`
is not modelled; its probabilistic content enters as follows. In
`probAtLeastTwo_div_le` the rows are independent and the output can be wrong only if at least
two rows carry an error, as in the proof of Prop. `prop:ed-distillation-error-rate`. In
`levelError_le` and `overhead_le_three` the per-level bound `p_ℓ ≤ Pr(|E| ≥ 2)/Pr(|E| = 0)` for
`n_ℓ = (2ℓ)²` rows of error rate `p_{ℓ-1}` is the hypothesis (the proof of property 1 applies
Prop. `prop:ed-distillation-error-rate` at every level). The stochastic-dominance lemmas of App. A
are not formalized.

**Corrected (false-source, attempt-count tail):** Lemma `prop:retry-count` claims that the
attempt count exceeds `log(1/ε)/log(1/p_fail)` with probability at most `ε`; this is false
(`attemptCount_tail_counterexample`, `p_fail = 1/2`, `ε = 3/10`), the bound holds for the event
`T ≥ log(1/ε)/log(1/p_fail) + 1` (`attemptTail_le`). **Local fix (zero rate):** Prop. `prop:2-epp`
claims a strict decrease of the error rate for every `p_X + p_Y + p_Z < 1/2`; at
`p_X = p_Y = p_Z = 0` the rate stays `0`, so the strict form needs a nonzero rate
(`TwoEPP.errorSum_lt`). Documented in
`docs/paper-gaps/pattison24_bell_distillation_scope.tex`.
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
  rw [← inv_pow, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (inv_nonneg.2 h1.le) hbase n

/-- `exp (4/3) ≤ 4`, used in `lemma:1mx-linear-bound`. -/
theorem exp_four_thirds_le : exp (4 / 3) ≤ 4 := by
  have h3 : exp (4 / 3) ^ 3 = exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h4 : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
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
    rw [Set.mem_Ioi, sub_pos, div_lt_one hnpos]; linarith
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

/-- **Lemma `lemma:error-recurrence`** (arXiv:2408.15936): the recurrence
`a_k = c k^{2^m} a_{k-1}²` has the closed form
`a_k = (∏_{i=1}^k i^{2^{k+m-i}}) c^{2^k-1} a_0^{2^k}`. -/
theorem error_recurrence (a : ℕ → ℝ) (c : ℝ) (m : ℕ)
    (h : ∀ k, a (k + 1) = c * ((k + 1 : ℕ) : ℝ) ^ 2 ^ m * a k ^ 2) (k : ℕ) :
    a k = (∏ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ 2 ^ (k + m - (i + 1))) *
      c ^ (2 ^ k - 1) * a 0 ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h, ih, prod_range_succ]
    have hprod : ∏ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ 2 ^ (k + 1 + m - (i + 1)) =
        (∏ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ 2 ^ (k + m - (i + 1))) ^ 2 := by
      rw [← prod_pow]
      refine prod_congr rfl fun i hi => ?_
      have hik : i < k := mem_range.1 hi
      rw [← pow_mul, ← pow_succ, show k + 1 + m - (i + 1) = k + m - (i + 1) + 1 by omega]
    rw [hprod, show k + 1 + m - (k + 1) = m by omega]
    have h1 := Nat.one_le_two_pow (n := k)
    have hc : c ^ (2 ^ (k + 1) - 1) = c * (c ^ (2 ^ k - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      rw [pow_succ]; omega
    rw [hc, pow_succ 2 k, pow_mul]
    ring

/-- The integer core of `lemma:error-recurrence-product`:
`(∏_{i=1}^k i^{2^{k-i}}) (k + 2) ≤ 2^{2^k}`. -/
theorem prod_pow_mul_le (k : ℕ) :
    (∏ i ∈ range k, (i + 1) ^ 2 ^ (k - (i + 1))) * (k + 2) ≤ 2 ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprod : ∏ i ∈ range (k + 1), (i + 1) ^ 2 ^ (k + 1 - (i + 1)) =
        (∏ i ∈ range k, (i + 1) ^ 2 ^ (k - (i + 1))) ^ 2 * (k + 1) := by
      rw [prod_range_succ, show k + 1 - (k + 1) = 0 by omega, pow_zero, pow_one, ← prod_pow]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hik : i < k := mem_range.1 hi
      rw [← pow_mul, ← pow_succ, show k + 1 - (i + 1) = k - (i + 1) + 1 by omega]
    rw [hprod, pow_succ 2 k, pow_mul]
    set Q := ∏ i ∈ range k, (i + 1) ^ 2 ^ (k - (i + 1))
    calc Q ^ 2 * (k + 1) * (k + 1 + 2) ≤ Q ^ 2 * (k + 2) ^ 2 := by
          rw [mul_assoc]; gcongr; nlinarith
      _ = (Q * (k + 2)) ^ 2 := by ring
      _ ≤ (2 ^ 2 ^ k) ^ 2 := by gcongr

/-- `lemma:error-recurrence-product` for natural `c ≥ k`:
`∏_{i=1}^k i^{2^{c-i}} ≤ 2^{2^c}`. -/
theorem prod_pow_le_nat {k c : ℕ} (hkc : k ≤ c) :
    ∏ i ∈ range k, (i + 1) ^ 2 ^ (c - (i + 1)) ≤ 2 ^ 2 ^ c := by
  have hQ : ∏ i ∈ range k, (i + 1) ^ 2 ^ (k - (i + 1)) ≤ 2 ^ 2 ^ k :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) (prod_pow_mul_le k)
  have hprod : ∏ i ∈ range k, (i + 1) ^ 2 ^ (c - (i + 1)) =
      (∏ i ∈ range k, (i + 1) ^ 2 ^ (k - (i + 1))) ^ 2 ^ (c - k) := by
    rw [← prod_pow]
    refine prod_congr rfl fun i hi => ?_
    have hik : i < k := mem_range.1 hi
    rw [← pow_mul, ← pow_add, show k - (i + 1) + (c - k) = c - (i + 1) by omega]
  rw [hprod, show 2 ^ c = 2 ^ k * 2 ^ (c - k) by rw [← pow_add]; congr 1; omega, pow_mul]
  exact Nat.pow_le_pow_left hQ _

/-- **Lemma `lemma:error-recurrence-product`** (arXiv:2408.15936), for every real `c`:
`∏_{i=1}^k i^{2^{c-i}} ≤ 2^{2^c}`. -/
theorem prod_rpow_le (k : ℕ) (c : ℝ) :
    ∏ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ (2 : ℝ) ^ (c - (i + 1 : ℕ)) ≤ (2 : ℝ) ^ (2 : ℝ) ^ c := by
  have hQ : ((∏ i ∈ range k, (i + 1) ^ 2 ^ (k - (i + 1)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 2 ^ k := by
    have := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (prod_pow_mul_le k)
    exact_mod_cast this
  have hfac : ∀ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ (2 : ℝ) ^ (c - (i + 1 : ℕ)) =
      ((((i + 1) ^ 2 ^ (k - (i + 1)) : ℕ) : ℝ)) ^ (2 : ℝ) ^ (c - k) := by
    intro i hi
    have hik : i < k := mem_range.1 hi
    have hexp :
        (2 : ℝ) ^ (c - (i + 1 : ℕ)) = ((2 ^ (k - (i + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (c - k) := by
      rw [show c - ((i + 1 : ℕ) : ℝ) = ((k - (i + 1) : ℕ) : ℝ) + (c - k) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_add (by norm_num),
        Real.rpow_natCast]
      push_cast; ring
    rw [hexp, Real.rpow_mul (by positivity), Real.rpow_natCast]
    push_cast; ring
  rw [prod_congr rfl hfac, Real.finsetProd_rpow _ _ (fun i _ => by positivity), ← Nat.cast_prod]
  calc ((∏ i ∈ range k, (i + 1) ^ 2 ^ (k - (i + 1)) : ℕ) : ℝ) ^ (2 : ℝ) ^ (c - k)
      ≤ ((2 : ℝ) ^ 2 ^ k) ^ (2 : ℝ) ^ (c - k) :=
        Real.rpow_le_rpow (by positivity) hQ (by positivity)
    _ = (2 : ℝ) ^ (2 : ℝ) ^ c := by
        rw [← Real.rpow_natCast 2 (2 ^ k), ← Real.rpow_mul (by norm_num)]
        congr 1
        rw [show (((2 ^ k : ℕ)) : ℝ) = (2 : ℝ) ^ (k : ℝ) by
          rw [Real.rpow_natCast]; push_cast; ring, ← Real.rpow_add (by norm_num)]
        ring_nf

/-! ## The output error rate of one round (Prop. `prop:ed-distillation-error-rate`) -/

/-- The probability of the error pattern `S` on `n` independent rows of error rate `p`. -/
def errProb (p : ℝ) (n : ℕ) (S : Finset (Fin n)) : ℝ := p ^ S.card * (1 - p) ^ (n - S.card)

/-- `Pr(|E| ≥ 2)` for `n` independent rows of error rate `p`. -/
def probAtLeastTwo (p : ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => 2 ≤ S.card), errProb p n S

/-- The error patterns have total probability one. -/
theorem sum_errProb (p : ℝ) (n : ℕ) : ∑ S : Finset (Fin n), errProb p n S = 1 := by
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset (Fin n))
  simp only [card_univ, Fintype.card_fin, add_sub_cancel, one_pow, powerset_univ] at this
  exact this

/-- `Pr(|E| ≥ 2) = 1 - (1-p)^n - n p (1-p)^{n-1}` (arXiv:2408.15936, proof of
Prop. `prop:ed-distillation-error-rate`). -/
theorem probAtLeastTwo_eq (p : ℝ) (n : ℕ) :
    probAtLeastTwo p n = 1 - (1 - p) ^ n - n * p * (1 - p) ^ (n - 1) := by
  classical
  have hsplit : ∀ S : Finset (Fin n), errProb p n S =
      (if 2 ≤ S.card then errProb p n S else 0) +
        (if S.card = 0 then errProb p n S else 0) + (if S.card = 1 then errProb p n S else 0) := by
    intro S
    by_cases h0 : S.card = 0
    · simp [h0]
    by_cases h1 : S.card = 1
    · simp [h1]
    · simp [h0, h1, show 2 ≤ S.card by omega]
  have htot := sum_errProb p n
  rw [Finset.sum_congr rfl (fun S _ => hsplit S), sum_add_distrib, sum_add_distrib] at htot
  have h0 : ∑ S : Finset (Fin n), (if S.card = 0 then errProb p n S else 0) = (1 - p) ^ n := by
    rw [← Finset.sum_filter]
    have : (univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [this, sum_singleton]; simp [errProb]
  have h1 : ∑ S : Finset (Fin n), (if S.card = 1 then errProb p n S else 0) =
      n * p * (1 - p) ^ (n - 1) := by
    rw [← Finset.sum_filter]
    have : ∀ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = 1),
        errProb p n S = p * (1 - p) ^ (n - 1) := by
      intro S hS
      rw [mem_filter] at hS
      simp [errProb, hS.2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have hc : ((univ : Finset (Finset (Fin n))).filter (fun S => S.card = 1)).card = n := by
      rw [show (univ : Finset (Finset (Fin n))).filter (fun S => S.card = 1) =
        powersetCard 1 univ by ext S; simp [mem_powersetCard]]
      simp
    rw [hc]; ring
  rw [h0, h1] at htot
  unfold probAtLeastTwo
  rw [Finset.sum_filter]
  linarith

/-- **Prop. `prop:ed-distillation-error-rate`** (arXiv:2408.15936), the bound of its proof:
for `n ≥ 4` rows with independent errors of rate `0 ≤ p ≤ 1/(2n)`,
`Pr(|E| ≥ 2) / Pr(|E| = 0) ≤ (n p / (1 - p))²`. The proof is the source's: the ratio is
`(1-p)^{-n} - 1 - n p/(1-p) ≤ e^y - 1 - y ≤ (e - 2) y²` with `y = n p/(1-p) ≤ 1`. -/
theorem probAtLeastTwo_div_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / (2 * n)) :
    probAtLeastTwo p n / (1 - p) ^ n ≤ (n * p / (1 - p)) ^ 2 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : p ≤ 1 / 8 := hp.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have h1p : 0 < 1 - p := by linarith
  have hpow : 0 < (1 - p) ^ n := pow_pos h1p n
  set y := n * p / (1 - p) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one h1p]
    have : (n : ℝ) * p ≤ 1 / 2 := by
      calc (n : ℝ) * p ≤ n * (1 / (2 * n)) := by gcongr
        _ = 1 / 2 := by field_simp
    linarith
  have hratio : probAtLeastTwo p n / (1 - p) ^ n = ((1 - p) ^ n)⁻¹ - 1 - y := by
    rw [probAtLeastTwo_eq p n, hy]
    have hsplit : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    field_simp
    rw [hsplit]
    ring
  rw [hratio]
  have hA := inv_one_sub_pow_le_exp n (show p < 1 by linarith)
  rw [← mul_div_assoc, ← hy] at hA
  have hB := exp_sub_one_sub_le hy0 hy1
  have he : exp 1 - 2 ≤ 1 := by
    have := Real.exp_one_lt_d9; linarith
  have : (exp 1 - 2) * y ^ 2 ≤ y ^ 2 := by
    have : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  linarith

/-! ## The attempt count of repeat-until-success (Lemma `prop:retry-count`) -/

/-- The probability that the attempt count is `t + 1`: `t` failures, then a success. -/
def attemptProb (pf : ℝ) (t : ℕ) : ℝ := pf ^ t * (1 - pf)

/-- The tail `Pr(T ≥ m)` of the attempt count `T`. -/
noncomputable def attemptTail (pf : ℝ) (m : ℕ) : ℝ :=
  ∑' t : ℕ, if m ≤ t + 1 then attemptProb pf t else 0

/-- **Lemma `prop:retry-count`, mean** (arXiv:2408.15936): `E[T] = 1/(1 - p_fail)`. -/
theorem expectedAttempts_eq {pf : ℝ} (h0 : 0 ≤ pf) (h1 : pf < 1) :
    HasSum (fun t : ℕ => ((t + 1 : ℕ) : ℝ) * attemptProb pf t) (1 / (1 - pf)) := by
  have hn : ‖pf‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hA := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one h0 h1)
  have hB := hA.mul_right (1 - pf)
  have h1p : 1 - pf ≠ 0 := by linarith
  convert hB using 1
  · funext t; simp [attemptProb]; ring
  · field_simp; ring

/-- **Lemma `prop:retry-count`, tail** (arXiv:2408.15936): `Pr(T ≥ m) = p_fail^{m-1}` for
`m ≥ 1`. -/
theorem attemptTail_eq {pf : ℝ} (h0 : 0 ≤ pf) (h1 : pf < 1) {m : ℕ} (hm : 1 ≤ m) :
    attemptTail pf m = pf ^ (m - 1) := by
  unfold attemptTail
  set f : ℕ → ℝ := fun t => if m ≤ t + 1 then attemptProb pf t else 0 with hf
  have hg : HasSum (fun t : ℕ => f (t + (m - 1))) (pf ^ (m - 1)) := by
    have := ((hasSum_geometric_of_lt_one h0 h1).mul_left (pf ^ (m - 1) * (1 - pf)))
    have h1p : 1 - pf ≠ 0 := by linarith
    convert this using 1
    · funext t
      simp only [hf, attemptProb, show m ≤ t + (m - 1) + 1 by omega, ↓reduceIte]
      ring
    · field_simp
  have hsum : ∑ i ∈ range (m - 1), f i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have : ¬ m ≤ i + 1 := by have := mem_range.1 hi; omega
    simp [hf, this]
  have := (hasSum_nat_add_iff' (m - 1)).1 (by rw [hsum, sub_zero]; exact hg)
  exact this.tsum_eq

/-- The corrected tail bound of Lemma `prop:retry-count`: the attempt count is at least
`log(1/ε)/log(1/p_fail) + 1` with probability at most `ε`. -/
theorem attemptTail_le {pf ε : ℝ} (h0 : 0 < pf) (h1 : pf < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {m : ℕ} (hm : Real.log (1 / ε) / Real.log (1 / pf) + 1 ≤ m) : attemptTail pf m ≤ ε := by
  have hlpf : 0 < Real.log (1 / pf) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := le_trans (by have := div_nonneg hle hlpf.le; linarith) hm
    exact_mod_cast this
  rw [attemptTail_eq h0.le h1 hm1]
  have hx : Real.log (1 / ε) / Real.log (1 / pf) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm1]; push_cast; linarith
  rw [div_le_iff₀ hlpf] at hx
  rw [one_div, Real.log_inv, one_div, Real.log_inv] at hx
  have hpow : Real.log (pf ^ (m - 1)) ≤ Real.log ε := by
    rw [Real.log_pow]; linarith
  exact (Real.log_le_log_iff (pow_pos h0 _) hε0).1 hpow

/-- **The printed tail bound of Lemma `prop:retry-count` is false** (arXiv:2408.15936): for
`p_fail = 1/2` and `ε = 3/10`, the threshold `x = log(1/ε)/log(1/p_fail)` lies in `(1, 2)`, so
the attempt count exceeds `x` exactly when `T ≥ 2`, which has probability `1/2 > ε`. -/
theorem attemptCount_tail_counterexample :
    1 < Real.log (1 / (3 / 10)) / Real.log (1 / (1 / 2)) ∧
      Real.log (1 / (3 / 10)) / Real.log (1 / (1 / 2)) < 2 ∧
      (3 / 10 : ℝ) < attemptTail (1 / 2) 2 := by
  have hl2 : 0 < Real.log (1 / (1 / 2) : ℝ) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [one_lt_div hl2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [div_lt_iff₀ hl2, ← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [attemptTail_eq (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- **Prop. `prop:ed-overhead`** (arXiv:2408.15936): if the protocol succeeds with probability
`1 - p_fail ≥ (1 - p)^n`, `n ≥ 4` and `0 ≤ p ≤ 1/n`, then the expected number of consumed Bell
pairs per output pair, `E[T] · n/(n-2)`, is at most `(3 n p + 1) n/(n-2)`. -/
theorem ed_overhead_le {n : ℕ} (hn : 4 ≤ n) {p pf : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / n)
    (hpf : (1 - p) ^ n ≤ 1 - pf) :
    1 / (1 - pf) * (n / (n - 2)) ≤ (3 * n * p + 1) * (n / (n - 2)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : p < 1 := hp.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hpos : 0 < (1 - p) ^ n := pow_pos (by linarith) n
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (by linarith) (by linarith))
  calc 1 / (1 - pf) ≤ 1 / (1 - p) ^ n := one_div_le_one_div_of_le hpos hpf
    _ = ((1 - p) ^ n)⁻¹ := one_div _
    _ ≤ 3 * n * p + 1 := inv_one_sub_pow_le_linear hn hp0 hp

/-! ## BDSW-2EPP (App. *BDSW-2EPP*, Prop. `prop:2-epp`) -/

namespace TwoEPP

/-- A one-qubit Pauli as its `(x, z)` bits: `I = (0,0)`, `X = (1,0)`, `Y = (1,1)`, `Z = (0,1)`. -/
abbrev Pauli := Bool × Bool

/-- The `(p_X, p_Y, p_Z)` Pauli channel, `p_I = 1 - p_X - p_Y - p_Z`. -/
def prob (pX pY pZ : ℝ) : Pauli → ℝ
  | (false, false) => 1 - pX - pY - pZ
  | (true, false) => pX
  | (true, true) => pY
  | (false, true) => pZ

/-- The check `ZZ` fails iff the two errors differ in their `X` bit (table of Prop. `prop:2-epp`).
-/
def accepts (e₁ e₂ : Pauli) : Bool := e₁.1 == e₂.1

/-- The residual logical error `L` of an accepted pair (table of Prop. `prop:2-epp`): the `X`
bit is shared, the `Z` bits add. -/
def residual (e₁ e₂ : Pauli) : Pauli := (e₁.1, xor e₁.2 e₂.2)

/-- The acceptance probability `A = Pr(¬FAIL)`. -/
def acceptProb (pX pY pZ : ℝ) : ℝ :=
  ∑ e₁ : Pauli, ∑ e₂ : Pauli, if accepts e₁ e₂ then prob pX pY pZ e₁ * prob pX pY pZ e₂ else 0

/-- The unnormalized probability `A p'_L` of accepting with residual error `L`. -/
def outWeight (pX pY pZ : ℝ) (L : Pauli) : ℝ :=
  ∑ e₁ : Pauli, ∑ e₂ : Pauli,
    if accepts e₁ e₂ ∧ residual e₁ e₂ = L then prob pX pY pZ e₁ * prob pX pY pZ e₂ else 0

/-- The sixteen-event table of Prop. `prop:2-epp` summed: with `p_I = 1 - p_X - p_Y - p_Z`,
`A = p_I² + p_X² + p_Y² + p_Z² + 2 p_I p_Z + 2 p_X p_Y`. -/
theorem acceptProb_eq (pX pY pZ : ℝ) :
    acceptProb pX pY pZ = (1 - pX - pY - pZ) ^ 2 + pX ^ 2 + pY ^ 2 + pZ ^ 2 +
      2 * (1 - pX - pY - pZ) * pZ + 2 * pX * pY := by
  simp [acceptProb, accepts, prob, Fintype.sum_prod_type]; ring

/-- The output channel of Prop. `prop:2-epp`: `A p'_I = p_I² + p_Z²`, `A p'_X = p_X² + p_Y²`,
`A p'_Y = 2 p_X p_Y`, `A p'_Z = 2 p_I p_Z`. -/
theorem outWeight_eq (pX pY pZ : ℝ) :
    outWeight pX pY pZ (false, false) = (1 - pX - pY - pZ) ^ 2 + pZ ^ 2 ∧
    outWeight pX pY pZ (true, false) = pX ^ 2 + pY ^ 2 ∧
    outWeight pX pY pZ (true, true) = 2 * pX * pY ∧
    outWeight pX pY pZ (false, true) = 2 * (1 - pX - pY - pZ) * pZ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [outWeight, accepts, residual, prob, Fintype.sum_prod_type] <;> ring

/-- The output weights sum to the acceptance probability. -/
theorem sum_outWeight (pX pY pZ : ℝ) :
    ∑ L : Pauli, outWeight pX pY pZ L = acceptProb pX pY pZ := by
  obtain ⟨h1, h2, h3, h4⟩ := outWeight_eq pX pY pZ
  rw [acceptProb_eq, Fintype.sum_prod_type]
  simp [h1, h2, h3, h4]; ring

/-- **Prop. `prop:2-epp`** (arXiv:2408.15936, App. *BDSW-2EPP*): if `p_Z ≤ p_X`, `p_Z ≤ p_Y`,
`0 < p_X + p_Y + p_Z < 1/2`, then the acceptance probability is positive and the output error
rate is smaller: `p'_X + p'_Y + p'_Z < p_X + p_Y + p_Z`, i.e. `p'_I > p_I`.

**Local fix (zero rate):** the source states it for every `p_X + p_Y + p_Z < 1/2`; at
`p_X = p_Y = p_Z = 0` both rates are `0` (`errorSum_zero`). The source's proof bounds
`(p_Z - ε)(4ε² + 4p_Z - 1)` below by `-ε(4ε² + 4p_Z - 1)`, which has the wrong direction for a
negative second factor; the conclusion holds because `p_Z < ε` (here `ε = 1/2 - p_X - p_Y`). -/
theorem errorSum_lt {pX pY pZ : ℝ} (hZ : 0 ≤ pZ) (hZX : pZ ≤ pX) (hZY : pZ ≤ pY)
    (hpos : 0 < pX + pY + pZ) (hhalf : pX + pY + pZ < 1 / 2) :
    0 < acceptProb pX pY pZ ∧
      1 - pX - pY - pZ < outWeight pX pY pZ (false, false) / acceptProb pX pY pZ := by
  rw [acceptProb_eq, (outWeight_eq pX pY pZ).1]
  set ε := 1 / 2 - pX - pY with hε
  have hA : (1 - pX - pY - pZ) ^ 2 + pX ^ 2 + pY ^ 2 + pZ ^ 2 + 2 * (1 - pX - pY - pZ) * pZ +
      2 * pX * pY = (1 + 4 * ε ^ 2) / 2 := by rw [hε]; ring
  have hApos : 0 < (1 + 4 * ε ^ 2) / 2 := by positivity
  refine ⟨hA ▸ hApos, ?_⟩
  rw [hA, lt_div_iff₀ hApos]
  -- `A (p'_I - p_I) = (p_Z - ε)(4ε² + 4 p_Z - 1) / 2`
  have hid : (1 - pX - pY - pZ) ^ 2 + pZ ^ 2 - (1 - pX - pY - pZ) * ((1 + 4 * ε ^ 2) / 2) =
      (pZ - ε) * (4 * ε ^ 2 + 4 * pZ - 1) / 2 := by rw [hε]; ring
  have h1 : pZ - ε < 0 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by rw [hε]; nlinarith
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h2 : 4 * ε ^ 2 + 4 * pZ - 1 < 0 := by
    have : 4 * pZ ≤ 1 - 2 * ε := by rw [hε]; linarith
    nlinarith
  have : 0 < (pZ - ε) * (4 * ε ^ 2 + 4 * pZ - 1) / 2 := by
    have := mul_pos_of_neg_of_neg h1 h2; linarith
  linarith

/-- At zero noise the rate does not decrease strictly: the degenerate case excluded in
`errorSum_lt`. -/
theorem errorSum_zero :
    outWeight 0 0 0 (false, false) / acceptProb 0 0 0 = 1 - 0 - 0 - 0 := by
  rw [acceptProb_eq, (outWeight_eq 0 0 0).1]; norm_num

end TwoEPP

/-! ## Concatenation (Thm. `thm:constant-overhead`) -/

/-- One level of the concatenated protocol: with `n = 4ℓ²` rows of error rate
`q ≤ 1/(8ℓ²)`, `Pr(|E| ≥ 2)/Pr(|E| = 0) ≤ 34 ℓ⁴ q²` (proof of property 1). -/
theorem level_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / (8 * (ℓ : ℝ) ^ 2)) :
    probAtLeastTwo q (4 * ℓ ^ 2) / (1 - q) ^ (4 * ℓ ^ 2) ≤ 34 * (ℓ : ℝ) ^ 4 * q ^ 2 := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hn : 4 ≤ 4 * ℓ ^ 2 := by nlinarith
  have hq' : q ≤ 1 / (2 * ((4 * ℓ ^ 2 : ℕ) : ℝ)) := by
    push_cast; rw [show 2 * (4 * (ℓ : ℝ) ^ 2) = 8 * (ℓ : ℝ) ^ 2 by ring]; exact hq
  refine (probAtLeastTwo_div_le hn hq0 hq').trans ?_
  have hq8 : q ≤ 1 / 8 := hq.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have h1q : 7 / 8 ≤ 1 - q := by linarith
  push_cast
  rw [div_pow, div_le_iff₀ (by nlinarith)]
  have : (1 - q) ^ 2 ≥ 49 / 64 := by nlinarith
  have hsq : 0 ≤ (ℓ : ℝ) ^ 4 * q ^ 2 := by positivity
  nlinarith

/-- `(j + 1)² ≤ 4^j` for `j ≥ 1`. -/
theorem sq_succ_le_four_pow {j : ℕ} (hj : 1 ≤ j) : (j + 1) ^ 2 ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    calc (j + 1 + 1) ^ 2 ≤ 4 * (j + 1) ^ 2 := by nlinarith
      _ ≤ 4 * 4 ^ j := by omega
      _ = 4 ^ (j + 1) := by ring

/-- **Thm. `thm:constant-overhead`, property 1** (arXiv:2408.15936): if the input error rate is
`p_0 ∈ [0, 1/2000]` and each level `ℓ + 1` of the concatenation (quadratic parity code of length
`n = (2(ℓ+1))²`) satisfies the bound of Prop. `prop:ed-distillation-error-rate` whenever its input
rate is at most `1/(2n)`, i.e.
`p_{ℓ+1} ≤ Pr(|E| ≥ 2)/Pr(|E| = 0)` for `n` rows of rate `p_ℓ`, then
`p_ℓ ≤ (544 p_0)^{2^ℓ}/34` and `p_ℓ ≤ 1/(8(ℓ+1)²)` for every `ℓ`.

**Scope restriction (protocol level):** the per-level bound is a hypothesis; see the module
docstring. -/
theorem levelError_le (p : ℕ → ℝ) (hnn : ∀ ℓ, 0 ≤ p ℓ) (hp : p 0 ≤ 1 / 2000)
    (hrec : ∀ ℓ : ℕ, p ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) →
      p (ℓ + 1) ≤ probAtLeastTwo (p ℓ) (4 * (ℓ + 1) ^ 2) / (1 - p ℓ) ^ (4 * (ℓ + 1) ^ 2))
    (ℓ : ℕ) : p ℓ ≤ (544 * p 0) ^ 2 ^ ℓ / 34 ∧ p ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) := by
  -- the comparison sequence `b (ℓ + 1) = 34 (ℓ + 1)^4 b_ℓ²`
  let b : ℕ → ℝ := fun ℓ => Nat.rec (p 0) (fun k bk => 34 * ((k + 1 : ℕ) : ℝ) ^ 2 ^ 2 * bk ^ 2) ℓ
  have hb : ∀ k, b (k + 1) = 34 * ((k + 1 : ℕ) : ℝ) ^ 2 ^ 2 * b k ^ 2 := fun k => rfl
  have hb0 : b 0 = p 0 := rfl
  have hclosed := error_recurrence b 34 2 hb
  have hbound : ∀ k, b k ≤ (544 * p 0) ^ 2 ^ k / 34 := by
    intro k
    rw [hclosed k, hb0]
    have hP : (∏ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ 2 ^ (k + 2 - (i + 1))) ≤ 16 ^ 2 ^ k := by
      have h := prod_pow_le_nat (k := k) (c := k + 2) (by omega)
      have h' : ((∏ i ∈ range k, (i + 1) ^ 2 ^ (k + 2 - (i + 1)) : ℕ) : ℝ) ≤
          ((2 ^ 2 ^ (k + 2) : ℕ) : ℝ) := Nat.cast_le.2 h
      rw [Nat.cast_prod] at h'
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h'
      calc _ ≤ (2 : ℝ) ^ 2 ^ (k + 2) := h'
        _ = 16 ^ 2 ^ k := by rw [show 2 ^ (k + 2) = 4 * 2 ^ k by ring, pow_mul]; norm_num
    have h34 : (34 : ℝ) ^ (2 ^ k - 1) = 34 ^ 2 ^ k / 34 := by
      rw [eq_div_iff (by norm_num), ← pow_succ]; congr 1
      have := Nat.one_le_two_pow (n := k); omega
    rw [h34]
    have hp0 : 0 ≤ p 0 ^ 2 ^ k := pow_nonneg (hnn 0) _
    have : 0 ≤ (34 : ℝ) ^ 2 ^ k / 34 := by positivity
    calc (∏ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ 2 ^ (k + 2 - (i + 1))) * (34 ^ 2 ^ k / 34) *
          p 0 ^ 2 ^ k ≤ 16 ^ 2 ^ k * (34 ^ 2 ^ k / 34) * p 0 ^ 2 ^ k := by gcongr
      _ = (544 * p 0) ^ 2 ^ k / 34 := by
        rw [mul_pow, show (544 : ℝ) = 16 * 34 by norm_num, mul_pow]; ring
  -- the numerical step `(544/2000)^{2^j}/34 ≤ 1/(8(j+1)²)` for `j ≥ 1`
  have hnum : ∀ j : ℕ, 1 ≤ j → (544 * p 0) ^ 2 ^ j / 34 ≤ 1 / (8 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j hj
    have hr0 : 0 ≤ 544 * p 0 := by have := hnn 0; positivity
    have hr1 : 544 * p 0 ≤ 34 / 125 := by linarith
    have h2j : 2 * j ≤ 2 ^ j := by
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j _ ih => rw [pow_succ]; omega
    have hsq : (((j + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 ^ j := by exact_mod_cast sq_succ_le_four_pow hj
    have hrle : (544 * p 0) ^ 2 ^ j ≤ ((34 / 125) ^ 2) ^ j := by
      rw [← pow_mul]
      calc (544 * p 0) ^ 2 ^ j ≤ (544 * p 0) ^ (2 * j) :=
            pow_le_pow_of_le_one hr0 (hr1.trans (by norm_num)) h2j
        _ ≤ (34 / 125) ^ (2 * j) := pow_le_pow_left₀ hr0 hr1 _
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hprod : (4 : ℝ) ^ j * ((34 / 125) ^ 2) ^ j ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have := mul_le_mul hrle hsq hpos.le (by positivity)
    nlinarith
  have key : ∀ k, p k ≤ b k ∧ p k ≤ 1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    induction k with
    | zero => exact ⟨le_of_eq hb0.symm, by norm_num; linarith⟩
    | succ k ih =>
      have h1 := hrec k ih.2
      have h2 := level_step (ℓ := k + 1) (by omega) (hnn k) ih.2
      have hsq : p k ^ 2 ≤ b k ^ 2 := pow_le_pow_left₀ (hnn k) ih.1 2
      have hle : p (k + 1) ≤ b (k + 1) := by
        rw [hb, show (2 : ℕ) ^ 2 = 4 by norm_num]
        refine h1.trans (h2.trans ?_)
        gcongr
      exact ⟨hle, hle.trans ((hbound (k + 1)).trans (hnum (k + 1) (by omega)))⟩
  exact ⟨(key ℓ).1.trans (hbound ℓ), (key ℓ).2⟩

/-- `∏_{i=1}^ℓ (2i)² = 4^ℓ (ℓ!)²`. -/
theorem prod_four_sq (ℓ : ℕ) : ∏ i ∈ range ℓ, 4 * (i + 1) ^ 2 = 4 ^ ℓ * ℓ.factorial ^ 2 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [prod_range_succ, ih, Nat.factorial_succ]; ring

/-- **Thm. `thm:constant-overhead`, property 3, the count** (arXiv:2408.15936): if the memory of
the `ℓ`-concatenated protocol satisfies `M_0 = 0`, `M_ℓ ≤ n_ℓ K_{ℓ-1} + M_{ℓ-1}` (eq.
`eq:memory`), and the number of outputs satisfies `K_ℓ ≤ ∏_{i ≤ ℓ} n_i` with `n_i = (2i)²`, then
`M_ℓ ≤ ℓ 4^ℓ (ℓ!)²`. The source then reads off `M_ℓ = e^{O(ℓ log ℓ)}`. -/
theorem memory_le (M K : ℕ → ℕ) (hM0 : M 0 = 0)
    (hM : ∀ ℓ, M (ℓ + 1) ≤ 4 * (ℓ + 1) ^ 2 * K ℓ + M ℓ)
    (hK : ∀ ℓ, K ℓ ≤ ∏ i ∈ range ℓ, 4 * (i + 1) ^ 2) (ℓ : ℕ) :
    M ℓ ≤ ℓ * 4 ^ ℓ * ℓ.factorial ^ 2 := by
  induction ℓ with
  | zero => simp [hM0]
  | succ ℓ ih =>
    have hKℓ := (hK ℓ).trans_eq (prod_four_sq ℓ)
    have h1 : 4 * (ℓ + 1) ^ 2 * K ℓ ≤ 4 ^ (ℓ + 1) * (ℓ + 1).factorial ^ 2 := by
      calc 4 * (ℓ + 1) ^ 2 * K ℓ ≤ 4 * (ℓ + 1) ^ 2 * (4 ^ ℓ * ℓ.factorial ^ 2) := by gcongr
        _ = 4 ^ (ℓ + 1) * (ℓ + 1).factorial ^ 2 := by rw [Nat.factorial_succ]; ring
    have h2 : ℓ * 4 ^ ℓ * ℓ.factorial ^ 2 ≤ ℓ * 4 ^ (ℓ + 1) * (ℓ + 1).factorial ^ 2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by norm_num) (by omega)))
        (Nat.pow_le_pow_left (Nat.factorial_le (by omega)) 2)
    calc M (ℓ + 1) ≤ 4 * (ℓ + 1) ^ 2 * K ℓ + M ℓ := hM ℓ
      _ ≤ 4 ^ (ℓ + 1) * (ℓ + 1).factorial ^ 2 + ℓ * 4 ^ (ℓ + 1) * (ℓ + 1).factorial ^ 2 := by
        omega
      _ = (ℓ + 1) * 4 ^ (ℓ + 1) * (ℓ + 1).factorial ^ 2 := by ring

/-! ## Expected overhead and yield (Thm. `thm:constant-overhead`, property 2) -/

/-- The code-rate overhead factor `n_i / (n_i - 2) = 2 i² / (2 i² - 1)` has finite products
uniformly bounded by `283 / 100`. -/
theorem prod_codeRateOverhead_le (ℓ : ℕ) :
    (∏ j ∈ range ℓ, (4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) ≤
      283 / 100 := by
  set f : ℕ → ℝ := fun j => (4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)
  have hf_ge1 : ∀ j : ℕ, 1 ≤ f j := by
    intro j
    have hpos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2 := by
      have : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
      nlinarith
    rw [one_le_div hpos]
    linarith
  have hmono : ∀ a b : ℕ, a ≤ b → ∏ j ∈ range a, f j ≤ ∏ j ∈ range b, f j := by
    intro a b hab
    rw [← Finset.prod_range_mul_prod_Ico f hab]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun j _ => by linarith [hf_ge1 j])
      (Finset.prod_induction f (fun x => 1 ≤ x)
        (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl (fun j _ => hf_ge1 j))
  rcases le_or_gt ℓ 5 with hℓ | hℓ
  · refine (hmono ℓ 5 hℓ).trans ?_
    simp only [f, Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_add, Nat.cast_one]
    norm_num
  · have hsplit : ∏ j ∈ range ℓ, f j =
        (∏ j ∈ range 5, f j) * ∏ j ∈ Ico 5 ℓ, f j :=
      (Finset.prod_range_mul_prod_Ico f (by omega)).symm
    have hhead : ∏ j ∈ range 5, f j = 460800 / 180761 := by
      simp only [f, Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_add, Nat.cast_one]
      norm_num
    have hstep : ∀ j ∈ Ico 5 ℓ,
        f j ≤ exp (1 / (2 * (j : ℝ)) - 1 / (2 * ((j + 1 : ℕ) : ℝ))) := by
      intro j hj
      have hj5 : 5 ≤ j := (Finset.mem_Ico.1 hj).1
      have hjr : (5 : ℝ) ≤ j := by exact_mod_cast hj5
      have hden : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2 := by push_cast; nlinarith
      have hrew : f j = 1 + 2 / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2) := by
        simp only [f]; field_simp; ring
      rw [hrew, add_comm]
      refine (add_one_le_exp _).trans (exp_le_exp.2 ?_)
      have hdiff : 1 / (2 * (j : ℝ)) - 1 / (2 * ((j + 1 : ℕ) : ℝ)) =
          1 / (2 * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hdiff, div_le_div_iff₀ hden (by positivity)]
      push_cast; nlinarith
    have htail_prod : ∏ j ∈ Ico 5 ℓ, f j ≤ exp (1 / 10) := by
      calc ∏ j ∈ Ico 5 ℓ, f j
          ≤ ∏ j ∈ Ico 5 ℓ, exp (1 / (2 * (j : ℝ)) - 1 / (2 * ((j + 1 : ℕ) : ℝ))) := by
            gcongr with j hj
            · intro i _; linarith [hf_ge1 i]
            · exact hstep j hj
        _ = exp (∑ j ∈ Ico 5 ℓ, (1 / (2 * (j : ℝ)) - 1 / (2 * ((j + 1 : ℕ) : ℝ)))) :=
            (Real.exp_sum _ _).symm
        _ ≤ exp (1 / 10) := by
            apply exp_le_exp.2
            have htel : ∀ n : ℕ, 5 ≤ n →
                ∑ j ∈ Ico 5 n, (1 / (2 * (j : ℝ)) - 1 / (2 * ((j + 1 : ℕ) : ℝ))) =
                  1 / (2 * (5 : ℝ)) - 1 / (2 * (n : ℝ)) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => simp
              | succ n hn ih =>
                rw [Finset.sum_Ico_succ_top hn, ih]
                ring
            rw [htel ℓ (by omega)]
            have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
            have : 0 ≤ 1 / (2 * (ℓ : ℝ)) := by positivity
            linarith
    have hexp_bound : exp (1 / 10) ≤ 111 / 100 := by
      have h := exp_sub_one_sub_le (x := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
      have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      nlinarith
    rw [hsplit, hhead]
    have hprod_le : (460800 / 180761 : ℝ) * ∏ j ∈ Ico 5 ℓ, f j ≤
        (460800 / 180761 : ℝ) * (111 / 100) :=
      mul_le_mul_of_nonneg_left (htail_prod.trans hexp_bound) (by norm_num)
    linarith

/-- **Thm. `thm:constant-overhead`, property 2 (expected overhead `≤ 3`)** (arXiv:2408.15936):
under the same hypotheses as `levelError_le`, the expected total Bell-pair overhead factor
`∏_{j < ℓ} (3 n_{j+1} p_j + 1) * n_{j+1} / (n_{j+1} - 2)` (with `n_i = (2i)²`) is at most `3`
for every concatenation level `ℓ`. -/
theorem overhead_le_three (p : ℕ → ℝ) (hnn : ∀ ℓ, 0 ≤ p ℓ) (hp : p 0 ≤ 1 / 2000)
    (hrec : ∀ ℓ : ℕ, p ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) →
      p (ℓ + 1) ≤ probAtLeastTwo (p ℓ) (4 * (ℓ + 1) ^ 2) / (1 - p ℓ) ^ (4 * (ℓ + 1) ^ 2))
    (ℓ : ℕ) :
    (∏ j ∈ range ℓ,
        (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2))) ≤ 3 := by
  have hprod_split :
      (∏ j ∈ range ℓ,
          (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1) *
            ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2))) =
        (∏ j ∈ range ℓ, (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1)) *
          (∏ j ∈ range ℓ, (4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) :=
    Finset.prod_mul_distrib
  rw [hprod_split]
  have hp1 : p 1 ≤ 1 / 200000 := by
    have h0 := (levelError_le p hnn hp hrec 0).2
    have hstep := (hrec 0 h0).trans
      (probAtLeastTwo_div_le (n := 4) (by omega) (hnn 0) (by norm_num at h0 ⊢; linarith))
    have hfrac : (4 : ℝ) * p 0 / (1 - p 0) ≤ 4 * (1 / 2000) / (1 - 1 / 2000) := by
      have h1p : 0 < 1 - p 0 := by linarith
      rw [div_le_div_iff₀ h1p (by norm_num)]; linarith
    have hsq : ((4 : ℝ) * p 0 / (1 - p 0)) ^ 2 ≤ (4 * (1 / 2000) / (1 - 1 / 2000)) ^ 2 := by
      have hpos : 0 ≤ (4 : ℝ) * p 0 / (1 - p 0) :=
        div_nonneg (mul_nonneg (by norm_num) (hnn 0)) (by linarith)
      exact pow_le_pow_left₀ hpos hfrac 2
    have hnum : ((4 : ℝ) * (1 / 2000) / (1 - 1 / 2000)) ^ 2 ≤ 1 / 200000 := by norm_num
    simpa using hstep.trans (hsq.trans hnum)
  have hp2 : p 2 ≤ 1 / 1000000 := by
    have h1 := (levelError_le p hnn hp hrec 1).2
    have hstep := (hrec 1 h1).trans
      (probAtLeastTwo_div_le (n := 16) (by omega) (hnn 1) (by norm_num at h1 ⊢; linarith))
    have hfrac : (16 : ℝ) * p 1 / (1 - p 1) ≤ 16 * (1 / 200000) / (1 - 1 / 200000) := by
      have h1p : 0 < 1 - p 1 := by linarith
      rw [div_le_div_iff₀ h1p (by norm_num)]; linarith
    have hsq : ((16 : ℝ) * p 1 / (1 - p 1)) ^ 2 ≤
        (16 * (1 / 200000) / (1 - 1 / 200000)) ^ 2 := by
      have hpos : 0 ≤ (16 : ℝ) * p 1 / (1 - p 1) :=
        div_nonneg (mul_nonneg (by norm_num) (hnn 1)) (by linarith)
      exact pow_le_pow_left₀ hpos hfrac 2
    have hnum : ((16 : ℝ) * (1 / 200000) / (1 - 1 / 200000)) ^ 2 ≤ 1 / 1000000 := by norm_num
    simpa using hstep.trans (hsq.trans hnum)
  have hterm_tail : ∀ j : ℕ, 3 ≤ j →
      3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j ≤ (3 / 34 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) := by
    intro j hj
    have h2j : 2 * (j + 1) ≤ 2 ^ j := by
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j _ ih =>
        calc 2 * (j + 1 + 1) ≤ 2 * (2 * (j + 1)) := by omega
          _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (j + 1) := by ring
    have hle := (levelError_le p hnn hp hrec j).1
    have hr0 : 0 ≤ 544 * p 0 := by have := hnn 0; positivity
    have hr1 : 544 * p 0 ≤ 34 / 125 := by linarith
    have hpow : (544 * p 0) ^ 2 ^ j ≤ ((34 / 125 : ℝ) ^ 2) ^ (j + 1) := by
      rw [← pow_mul]
      calc (544 * p 0) ^ 2 ^ j ≤ (544 * p 0) ^ (2 * (j + 1)) :=
            pow_le_pow_of_le_one hr0 (hr1.trans (by norm_num)) h2j
        _ ≤ (34 / 125 : ℝ) ^ (2 * (j + 1)) := pow_le_pow_left₀ hr0 hr1 _
    have hsq : (((j + 1 : ℕ) : ℝ)) ^ 2 ≤ (4 : ℝ) ^ j := by
      exact_mod_cast sq_succ_le_four_pow (by omega : 1 ≤ j)
    have h4sq : 4 * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (j + 1) := by
      calc 4 * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ j := by gcongr
        _ = (4 : ℝ) ^ (j + 1) := (pow_succ' _ _).symm
    have hpj_le : p j ≤ ((34 / 125 : ℝ) ^ 2) ^ (j + 1) / 34 :=
      hle.trans (div_le_div_of_nonneg_right hpow (by norm_num))
    calc 3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j
        ≤ 3 * (4 : ℝ) ^ (j + 1) * (((34 / 125 : ℝ) ^ 2) ^ (j + 1) / 34) := by
          have := hnn j
          gcongr
      _ = (3 / 34 : ℝ) * (4 * (34 / 125 : ℝ) ^ 2) ^ (j + 1) := by
          rw [mul_pow]; ring
      _ ≤ (3 / 34 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) := by
          gcongr; norm_num
  have hsum_le : ∑ j ∈ range ℓ, 3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j ≤ 1 / 100 := by
    have hnn_term : ∀ j : ℕ, 0 ≤ 3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j := fun j => by
      have := hnn j; positivity
    set s : ℕ → ℝ := fun j => 3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j
    have hle_max : ∑ j ∈ range ℓ, s j ≤ ∑ j ∈ range (max ℓ 3), s j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left ℓ 3))
        fun j _ _ => hnn_term j
    have hsplit_s : ∑ j ∈ range (max ℓ 3), s j =
        (∑ j ∈ range 3, s j) + ∑ j ∈ Ico 3 (max ℓ 3), s j :=
      (Finset.sum_range_add_sum_Ico s (le_max_right ℓ 3)).symm
    have hfirst3 : ∑ j ∈ range 3, s j ≤ 7 / 1000 := by
      simp only [s, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      linarith
    have htail_s : ∑ j ∈ Ico 3 (max ℓ 3), s j ≤ 1 / 500 := by
      calc ∑ j ∈ Ico 3 (max ℓ 3), s j
          ≤ ∑ j ∈ Ico 3 (max ℓ 3), (3 / 34 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) :=
            Finset.sum_le_sum fun j hj => hterm_tail j (Finset.mem_Ico.1 hj).1
        _ = (3 / 34 : ℝ) * ∑ j ∈ Ico 3 (max ℓ 3), (1 / 3 : ℝ) ^ (j + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 / 34 : ℝ) * (1 / 54 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hsub : ∑ j ∈ Ico 3 (max ℓ 3), (1 / 3 : ℝ) ^ (j + 1) =
                (1 / 81 : ℝ) * ∑ k ∈ range (max ℓ 3 - 3), (1 / 3 : ℝ) ^ k := by
              rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show 3 + k + 1 = 4 + k by omega, pow_add]; norm_num
            rw [hsub]
            have hgeom : ∑ k ∈ range (max ℓ 3 - 3), (1 / 3 : ℝ) ^ k ≤ 3 / 2 := by
              have h := geom_sum_eq (show (1 / 3 : ℝ) ≠ 1 by norm_num) (max ℓ 3 - 3)
              have hrew : ((1 / 3 : ℝ) ^ (max ℓ 3 - 3) - 1) / (1 / 3 - 1) =
                  (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (max ℓ 3 - 3)) := by ring
              rw [h, hrew]
              have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (max ℓ 3 - 3) := by positivity
              linarith
            linarith
        _ ≤ 1 / 500 := by norm_num
    linarith
  have hretry_le :
      (∏ j ∈ range ℓ, (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1)) ≤ 102 / 100 := by
    calc (∏ j ∈ range ℓ, (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1))
        ≤ ∏ j ∈ range ℓ, exp (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j) := by
          gcongr with j _
          · intro i _; have := hnn i; positivity
          · exact add_one_le_exp _
      _ = exp (∑ j ∈ range ℓ, 3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j) :=
          (Real.exp_sum _ _).symm
      _ ≤ exp (1 / 100) := exp_le_exp.2 hsum_le
      _ ≤ 102 / 100 := by
          have h := exp_sub_one_sub_le (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num)
          have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          nlinarith
  have hcode_le := prod_codeRateOverhead_le ℓ
  have hcode_nn :
      0 ≤ ∏ j ∈ range ℓ, (4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2) :=
    Finset.prod_nonneg fun j _ => by
      have : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
      have hden : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2 := by nlinarith
      positivity
  have hprod_le :
      (∏ j ∈ range ℓ, (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1)) *
        (∏ j ∈ range ℓ, (4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) ≤
      (102 / 100 : ℝ) * (283 / 100) :=
    mul_le_mul hretry_le hcode_le hcode_nn (by norm_num)
  linarith

/-- **Thm. `thm:constant-overhead`, property 2 (expected yield `≥ 1/3`)** (arXiv:2408.15936):
the reciprocal of the expected overhead product is at least `1/3` for every level `ℓ`. -/
theorem yield_ge_one_third (p : ℕ → ℝ) (hnn : ∀ ℓ, 0 ≤ p ℓ) (hp : p 0 ≤ 1 / 2000)
    (hrec : ∀ ℓ : ℕ, p ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) →
      p (ℓ + 1) ≤ probAtLeastTwo (p ℓ) (4 * (ℓ + 1) ^ 2) / (1 - p ℓ) ^ (4 * (ℓ + 1) ^ 2))
    (ℓ : ℕ) :
    (1 / 3 : ℝ) ≤
      (∏ j ∈ range ℓ,
        (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)))⁻¹ := by
  have hpos :
      0 < ∏ j ∈ range ℓ,
        (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * p j + 1) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) :=
    Finset.prod_pos fun j _ => by
      have h1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
      have hden : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2 := by nlinarith
      have hpj := hnn j
      positivity
  rw [one_div]
  exact inv_anti₀ hpos (overhead_le_three p hnn hp hrec ℓ)

end BellDistillation
