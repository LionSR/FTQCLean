/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The rate of a concatenation of growing codes

Concatenating a sequence of `[[n_l, k_l, d]]` codes, `l = 1, …, L`, gives a code with
`∏ n_l` physical and `∏ k_l` logical qubits, whose rate is the product `∏ k_l / n_l`. Yamasaki
and Koashi observe that if `∑ (n_l - k_l) / n_l < ∞` the rate stays bounded below by the
positive infinite product `∏_{l ≥ 1} k_l / n_l`, uniformly in the number of levels: the
concatenation of the quantum Hamming codes `[[2^r - 1, 2^r - 1 - 2r, 3]]` with `r_l = l + 2` has
a rate bounded below by a positive constant.

The codes are indexed so that `n (l + 1)` and `k (l + 1)` are the parameters of the code at
level `l + 1`, as in the source, which numbers the levels from `1`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Concatenated code constructed from a sequence of
quantum Hamming codes", eqs. `n`, `infinite_product`, `infinite_sum`, `rate`, and Theorem
`general_rate`.

This file proves the rate statement of the theorem, for the numbers `n_l`, `k_l`. The first
statement, that the interleaved concatenation of `[[n_l, k_l, d]]` codes has parameters
`∏ n_l`, `∏ k_l` and distance at least `d^L`, is proved for Calderbank–Shor–Steane codes in
`FTQCLean/Stabilizer/Concatenation/InterleavedConcatenation.lean`.

**Correction (Yamasaki–Koashi, Theorem `general_rate`):** the printed theorem allows `k_l = 0`,
in which case the rate is zero; the codes are taken to encode at least one qubit. The strict
inequality between the rate at level `L` and the infinite product needs a later code with
`k_l < n_l`, which holds for every code of distance at least two; it is stated under that
hypothesis.

## Main definitions

* `ConcatRate.rate n k L`: the rate `∏_{l=1}^{L} k_l / n_l` of the concatenation of `L` levels.
* `ConcatRate.hammingN r`, `ConcatRate.hammingK r`: the parameters `2^r - 1` and
  `2^r - 1 - 2 r` of the quantum Hamming code `Q_r`.

## Main statements

* `ConcatRate.tprod_pos`, `ConcatRate.tprod_le_rate`, `ConcatRate.tprod_lt_rate`: Theorem
  `general_rate`, the rate part.
* `ConcatRate.exists_pos_le_rate`: the rate is bounded below by a positive constant.
* `ConcatRate.hamming_tprod_pos`, `ConcatRate.hamming_tprod_le_rate`: the concatenation of the
  quantum Hamming codes with `r_l = l + 2` (eq. `rate`).
* `ConcatRate.hammingLogR`, `ConcatRate.summable_hamming_log`, `ConcatRate.hamming_log_tprod_pos`,
  `ConcatRate.hamming_log_tprod_le_rate`: the logarithmic growth schedule
  `r_l = max 3 ⌈β log₂ l⌉` for any `β > 1`.
-/

open Finset

namespace ConcatRate

/-- The rate `∏_{l=1}^{L} k_l / n_l` of the concatenation of the codes of levels `1, …, L`
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `n`). -/
noncomputable def rate (n k : ℕ → ℕ) (L : ℕ) : ℝ :=
  ∏ l ∈ range L, (k (l + 1) : ℝ) / n (l + 1)

section General

variable {n k : ℕ → ℕ}

/-- The factor `k_l / n_l` is `1` minus the summand `(n_l - k_l) / n_l`. -/
private theorem div_eq_one_add {l : ℕ} (hn : 0 < n (l + 1)) :
    (k (l + 1) : ℝ) / n (l + 1) = 1 + -(((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) := by
  have : (n (l + 1) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem summable_log (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1))
    (hsum : Summable fun l => ((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) :
    Summable fun l => Real.log ((k (l + 1) : ℝ) / n (l + 1)) := by
  have h := Real.summable_log_one_add_of_summable hsum.neg
  refine h.congr fun l => ?_
  rw [div_eq_one_add ((hk l).trans_le (hkn l))]

private theorem factor_pos (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1)) (l : ℕ) :
    0 < (k (l + 1) : ℝ) / n (l + 1) :=
  div_pos (by exact_mod_cast hk l) (by exact_mod_cast (hk l).trans_le (hkn l))

private theorem log_factor_nonpos (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1))
    (l : ℕ) : Real.log ((k (l + 1) : ℝ) / n (l + 1)) ≤ 0 := by
  refine Real.log_nonpos (factor_pos hk hkn l).le ?_
  rw [div_le_one (by exact_mod_cast (hk l).trans_le (hkn l))]
  exact_mod_cast hkn l

private theorem tprod_eq_exp (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1))
    (hsum : Summable fun l => ((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) :
    ∏' l, (k (l + 1) : ℝ) / n (l + 1) = Real.exp (∑' l, Real.log ((k (l + 1) : ℝ) / n (l + 1))) :=
  (Real.rexp_tsum_eq_tprod (factor_pos hk hkn) (summable_log hk hkn hsum)).symm

private theorem rate_eq_exp (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1))
    (L : ℕ) : rate n k L = Real.exp (∑ l ∈ range L, Real.log ((k (l + 1) : ℝ) / n (l + 1))) := by
  rw [Real.exp_sum, rate]
  exact prod_congr rfl fun l _ => (Real.exp_log (factor_pos hk hkn l)).symm

/-- **The infinite product is positive** (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem
`general_rate`, with eqs. `infinite_product` and `infinite_sum`): if every code encodes at least
one qubit and `∑_{l ≥ 1} (n_l - k_l) / n_l` converges, then `∏_{l ≥ 1} k_l / n_l > 0`. -/
theorem tprod_pos (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1))
    (hsum : Summable fun l => ((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) :
    0 < ∏' l, (k (l + 1) : ℝ) / n (l + 1) := by
  rw [tprod_eq_exp hk hkn hsum]
  exact Real.exp_pos _

/-- **The rate is at least the infinite product** (Yamasaki–Koashi, arXiv:2207.08826v3,
Theorem `general_rate`, eq. `infinite_product`): under the hypotheses of `tprod_pos`, the rate
of the concatenation of any number `L` of levels is at least `∏_{l ≥ 1} k_l / n_l`. -/
theorem tprod_le_rate (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1))
    (hsum : Summable fun l => ((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) (L : ℕ) :
    ∏' l, (k (l + 1) : ℝ) / n (l + 1) ≤ rate n k L := by
  have hs := summable_log hk hkn hsum
  rw [tprod_eq_exp hk hkn hsum, rate_eq_exp hk hkn L, ← hs.sum_add_tsum_nat_add L]
  refine Real.exp_le_exp.mpr ?_
  have : ∑' i, Real.log ((k (i + L + 1) : ℝ) / n (i + L + 1)) ≤ 0 :=
    tsum_nonpos fun i => log_factor_nonpos hk hkn (i + L)
  linarith

/-- **The strict inequality of Theorem `general_rate`** (Yamasaki–Koashi, arXiv:2207.08826v3):
if moreover every code has `k_l < n_l` (as every code of distance at least two does), the rate
at level `L` is strictly larger than the infinite product. -/
theorem tprod_lt_rate (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) < n (l + 1))
    (hsum : Summable fun l => ((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) (L : ℕ) :
    ∏' l, (k (l + 1) : ℝ) / n (l + 1) < rate n k L := by
  have hkn' : ∀ l, k (l + 1) ≤ n (l + 1) := fun l => (hkn l).le
  have hs := summable_log hk hkn' hsum
  rw [tprod_eq_exp hk hkn' hsum, rate_eq_exp hk hkn' L, ← hs.sum_add_tsum_nat_add L]
  refine Real.exp_lt_exp.mpr ?_
  have hneg : 0 < ∑' i, -Real.log ((k (i + L + 1) : ℝ) / n (i + L + 1)) := by
    refine ((summable_nat_add_iff L).mpr hs).neg.tsum_pos
      (fun i => neg_nonneg.mpr (log_factor_nonpos hk hkn' (i + L))) 0 ?_
    refine neg_pos.mpr (Real.log_neg (factor_pos hk hkn' (0 + L)) ?_)
    rw [div_lt_one (by exact_mod_cast (hk _).trans (hkn _))]
    exact_mod_cast hkn (0 + L)
  rw [tsum_neg] at hneg
  linarith

/-- **Non-vanishing rate** (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate` and
eq. `rate`): the rate of the concatenation is bounded below by a positive constant, uniformly in
the number of levels. -/
theorem exists_pos_le_rate (hk : ∀ l, 0 < k (l + 1)) (hkn : ∀ l, k (l + 1) ≤ n (l + 1))
    (hsum : Summable fun l => ((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) :
    ∃ R : ℝ, 0 < R ∧ ∀ L, R ≤ rate n k L :=
  ⟨_, tprod_pos hk hkn hsum, tprod_le_rate hk hkn hsum⟩

end General

/-! ### The quantum Hamming codes -/

section Hamming

/-- The length `N_r = 2^r - 1` of the quantum Hamming code `Q_r` (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `N_r`). -/
def hammingN (r : ℕ) : ℕ := 2 ^ r - 1

/-- The number `K_r = 2^r - 1 - 2 r` of logical qubits of the quantum Hamming code `Q_r`
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `K_r`). -/
def hammingK (r : ℕ) : ℕ := 2 ^ r - 1 - 2 * r

/-- `2 r + 1 < 2 ^ r` for `r ≥ 3`. -/
theorem two_mul_add_one_lt_two_pow {r : ℕ} (hr : 3 ≤ r) : 2 * r + 1 < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

theorem hammingK_pos {r : ℕ} (hr : 3 ≤ r) : 0 < hammingK r := by
  have := two_mul_add_one_lt_two_pow hr
  unfold hammingK
  omega

theorem hammingK_lt_hammingN {r : ℕ} (hr : 3 ≤ r) : hammingK r < hammingN r := by
  have := two_mul_add_one_lt_two_pow hr
  unfold hammingK hammingN
  omega

/-- `(N_r - K_r) / N_r = 2 r / (2^r - 1)` (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `n`). -/
theorem hamming_sub_div {r : ℕ} (hr : 3 ≤ r) :
    ((hammingN r : ℝ) - hammingK r) / hammingN r = 2 * r / (2 ^ r - 1) := by
  have h := two_mul_add_one_lt_two_pow hr
  have h1 : 1 ≤ 2 ^ r := by omega
  unfold hammingK hammingN
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub h1]
  push_cast
  ring

/-- `2 r / (2^r - 1) ≤ 4 r (1/2)^r` for `r ≥ 1`. -/
private theorem two_mul_div_le {r : ℕ} (hr : 1 ≤ r) :
    2 * (r : ℝ) / (2 ^ r - 1) ≤ 4 * ((r : ℝ) ^ 1 * (1 / 2) ^ r) := by
  have h2 : (2 : ℝ) ≤ 2 ^ r := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ r := pow_le_pow_right₀ one_le_two hr
  have hpos : (0 : ℝ) < 2 ^ r - 1 := by linarith
  rw [div_le_iff₀ hpos, one_div_pow, pow_one]
  have : (2 : ℝ) ^ r - 1 ≥ 2 ^ r / 2 := by linarith
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  calc 2 * (r : ℝ) = 4 * (r * (1 / 2 ^ r)) * (2 ^ r / 2) := by field_simp; ring
    _ ≤ 4 * (r * (1 / 2 ^ r)) * (2 ^ r - 1) := by gcongr

/-- The summability of `∑_{l ≥ 1} (N_{r_l} - K_{r_l}) / N_{r_l}` for `r_l = l + 2`
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `infinite_sum`). -/
theorem summable_hamming :
    Summable fun l : ℕ =>
      ((hammingN (l + 1 + 2) : ℝ) - hammingK (l + 1 + 2)) / hammingN (l + 1 + 2) := by
  have hg : Summable fun r : ℕ => 4 * ((r : ℝ) ^ 1 * (1 / 2) ^ r) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2)
      (by norm_num)).mul_left 4
  have hg' := (summable_nat_add_iff 3).mpr hg
  refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_) hg'
  · rw [hamming_sub_div (by omega)]
    have : (1 : ℝ) ≤ 2 ^ (l + 1 + 2) := one_le_pow₀ one_le_two
    exact div_nonneg (by positivity) (by linarith)
  · rw [hamming_sub_div (by omega)]
    have := two_mul_div_le (r := l + 1 + 2) (by omega)
    simpa [add_assoc] using this

/-- **The concatenated quantum Hamming code has non-vanishing rate** (Yamasaki–Koashi,
arXiv:2207.08826v3, eqs. `infinite_product`–`rate`): for `r_l = l + 2` the infinite product
`∏_{l ≥ 1} K_{r_l} / N_{r_l}` is positive. -/
theorem hamming_tprod_pos :
    0 < ∏' l : ℕ, (hammingK (l + 1 + 2) : ℝ) / hammingN (l + 1 + 2) :=
  tprod_pos (n := fun l => hammingN (l + 2)) (k := fun l => hammingK (l + 2))
    (fun l => hammingK_pos (by omega)) (fun l => (hammingK_lt_hammingN (by omega)).le)
    summable_hamming

/-- **The rate `R(L) = K^{(L)} / N^{(L)}` of the concatenated quantum Hamming code is at least
`1 / η_∞ = ∏_{l ≥ 1} K_{r_l} / N_{r_l} > 0`** for every number `L` of levels, with
`r_l = l + 2` (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `rate`). -/
theorem hamming_tprod_le_rate (L : ℕ) :
    ∏' l : ℕ, (hammingK (l + 1 + 2) : ℝ) / hammingN (l + 1 + 2)
      ≤ rate (fun l => hammingN (l + 2)) (fun l => hammingK (l + 2)) L :=
  tprod_le_rate (n := fun l => hammingN (l + 2)) (k := fun l => hammingK (l + 2))
    (fun l => hammingK_pos (by omega)) (fun l => (hammingK_lt_hammingN (by omega)).le)
    summable_hamming L

/-- The logarithmic quantum Hamming level parameter `r_l = max 3 ⌈β log₂ l⌉` for `β > 1`. -/
noncomputable def hammingLogR (β : ℝ) (l : ℕ) : ℕ :=
  max 3 (Nat.ceil (β * Real.logb 2 l))

theorem three_le_hammingLogR (β : ℝ) (l : ℕ) : 3 ≤ hammingLogR β l := le_max_left _ _

/-- Summability of `∑_{l ≥ 1} (N_{r_l} - K_{r_l}) / N_{r_l}` for `r_l = max 3 ⌈β log₂ l⌉`
whenever `β > 1` (Yamasaki–Koashi, arXiv:2207.08826v3). -/
theorem summable_hamming_log {β : ℝ} (hβ : 1 < β) :
    Summable fun l : ℕ =>
      ((hammingN (hammingLogR β (l + 1)) : ℝ) - hammingK (hammingLogR β (l + 1))) /
        hammingN (hammingLogR β (l + 1)) := by
  set ε : ℝ := (β - 1) / 2
  have hε : 0 < ε := by positivity
  have hexp : 1 < β - ε := by simp only [ε]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 4 * (4 + β / (ε * Real.log 2))
  have hC : 0 ≤ C := by positivity
  have hpser : Summable fun l : ℕ => C * (1 / ((l + 1 : ℕ) : ℝ) ^ (β - ε)) := by
    have h1 : Summable fun n : ℕ => 1 / (n : ℝ) ^ (β - ε) :=
      Real.summable_one_div_nat_rpow.2 hexp
    exact ((summable_nat_add_iff 1).2 h1).mul_left C
  refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_) hpser
  · rw [hamming_sub_div (three_le_hammingLogR β (l + 1))]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ hammingLogR β (l + 1) := one_le_pow₀ one_le_two
    exact div_nonneg (by positivity) (by linarith)
  · set r : ℕ := hammingLogR β (l + 1)
    have hr3 : 3 ≤ r := three_le_hammingLogR β (l + 1)
    have hxpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    have hx1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
    have h2r_ge : ((l + 1 : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ r := by
      have hceil : β * Real.logb 2 (l + 1 : ℕ) ≤ (r : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
      calc ((l + 1 : ℕ) : ℝ) ^ β
          = ((2 : ℝ) ^ Real.logb 2 ((l + 1 : ℕ) : ℝ)) ^ β := by
              rw [Real.rpow_logb two_pos (by norm_num) hxpos]
        _ = (2 : ℝ) ^ (β * Real.logb 2 ((l + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul zero_le_two, mul_comm]
        _ ≤ (2 : ℝ) ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hceil
        _ = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
    have hlog_le : Real.logb 2 ((l + 1 : ℕ) : ℝ) ≤
        ((l + 1 : ℕ) : ℝ) ^ ε / (ε * Real.log 2) := by
      rw [Real.logb]
      have hεlog : ε * Real.log ((l + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ ε := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)
        rw [Real.log_rpow hxpos] at h1
        linarith
      rw [div_le_div_iff₀ hlog2 (mul_pos hε hlog2)]
      nlinarith
    have hr_le : (r : ℝ) ≤ (4 + β / (ε * Real.log 2)) * ((l + 1 : ℕ) : ℝ) ^ ε := by
      have hlog0 : 0 ≤ Real.logb 2 ((l + 1 : ℕ) : ℝ) := Real.logb_nonneg one_lt_two hx1
      have hceil_lt : (Nat.ceil (β * Real.logb 2 ((l + 1 : ℕ) : ℝ)) : ℝ) ≤
          β * Real.logb 2 ((l + 1 : ℕ) : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (a := β * Real.logb 2 ((l + 1 : ℕ) : ℝ))
          (mul_nonneg (by linarith) hlog0)).le
      have hmax : (r : ℝ) ≤ 4 + β * Real.logb 2 ((l + 1 : ℕ) : ℝ) := by
        rcases le_total 3 (Nat.ceil (β * Real.logb 2 ((l + 1 : ℕ) : ℝ))) with h | h
        · have : r = Nat.ceil (β * Real.logb 2 ((l + 1 : ℕ) : ℝ)) := max_eq_right h
          rw [this]; linarith
        · have : r = 3 := max_eq_left h
          rw [this]
          have h0 : 0 ≤ β * Real.logb 2 ((l + 1 : ℕ) : ℝ) := mul_nonneg (by linarith) hlog0
          have h34 : ((3 : ℕ) : ℝ) ≤ 4 := by norm_num
          linarith
      have hxε1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ ε := Real.one_le_rpow hx1 hε.le
      have hmul : β * Real.logb 2 ((l + 1 : ℕ) : ℝ) ≤
          β / (ε * Real.log 2) * ((l + 1 : ℕ) : ℝ) ^ ε := by
        calc β * Real.logb 2 ((l + 1 : ℕ) : ℝ)
            ≤ β * (((l + 1 : ℕ) : ℝ) ^ ε / (ε * Real.log 2)) :=
              mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ β by linarith)
          _ = β / (ε * Real.log 2) * ((l + 1 : ℕ) : ℝ) ^ ε := by ring
      linarith
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hsub_ge : (2 : ℝ) ^ r / 2 ≤ (2 : ℝ) ^ r - 1 := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two (by omega)
      linarith
    rw [hamming_sub_div hr3]
    calc 2 * (r : ℝ) / ((2 : ℝ) ^ r - 1)
        ≤ 2 * (r : ℝ) / ((2 : ℝ) ^ r / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsub_ge
      _ = 4 * (r : ℝ) / (2 : ℝ) ^ r := by ring
      _ ≤ 4 * ((4 + β / (ε * Real.log 2)) * ((l + 1 : ℕ) : ℝ) ^ ε) /
            ((l + 1 : ℕ) : ℝ) ^ β :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr_le (by norm_num))
            (Real.rpow_pos_of_pos hxpos β) h2r_ge
      _ = C * (1 / ((l + 1 : ℕ) : ℝ) ^ (β - ε)) := by
          simp only [C]
          rw [Real.rpow_sub hxpos]
          field_simp

/-- **Positive infinite rate for logarithmic Hamming growth `r_l = max 3 ⌈β log₂ l⌉` (`β > 1`)**. -/
theorem hamming_log_tprod_pos {β : ℝ} (hβ : 1 < β) :
    0 < ∏' l : ℕ, (hammingK (hammingLogR β (l + 1)) : ℝ) / hammingN (hammingLogR β (l + 1)) :=
  tprod_pos (n := fun l => hammingN (hammingLogR β l)) (k := fun l => hammingK (hammingLogR β l))
    (fun l => hammingK_pos (three_le_hammingLogR β (l + 1)))
    (fun l => (hammingK_lt_hammingN (three_le_hammingLogR β (l + 1))).le)
    (summable_hamming_log hβ)

/-- **Uniform positive rate lower bound for logarithmic Hamming growth `r_l = max 3 ⌈β log₂ l⌉`
(`β > 1`)**. -/
theorem hamming_log_tprod_le_rate {β : ℝ} (hβ : 1 < β) (L : ℕ) :
    ∏' l : ℕ, (hammingK (hammingLogR β (l + 1)) : ℝ) / hammingN (hammingLogR β (l + 1))
      ≤ rate (fun l => hammingN (hammingLogR β l)) (fun l => hammingK (hammingLogR β l)) L :=
  tprod_le_rate (n := fun l => hammingN (hammingLogR β l))
    (k := fun l => hammingK (hammingLogR β l))
    (fun l => hammingK_pos (three_le_hammingLogR β (l + 1)))
    (fun l => (hammingK_lt_hammingN (three_le_hammingLogR β (l + 1))).le)
    (summable_hamming_log hβ) L

end Hamming

end ConcatRate
