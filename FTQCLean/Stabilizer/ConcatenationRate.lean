/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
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

**Scope restriction (Yamasaki–Koashi, Theorem `general_rate`):** this file proves the rate
statement of the theorem, for the numbers `n_l`, `k_l`. The first statement of the theorem, that
the interleaved concatenation of `[[n_l, k_l, d]]` codes is a `[[∏ n_l, ∏ k_l, d^L]]` code, is
not formalized: the library's concatenation (`StabCode.concat`) uses inner codes with one
logical qubit. Documented in `docs/paper-gaps/yamasaki_koashi_general_rate.tex`.

**Local fix (Yamasaki–Koashi, Theorem `general_rate`):** the printed theorem allows `k_l = 0`,
in which case the rate is zero; the codes are taken to encode at least one qubit. The strict
inequality between the rate at level `L` and the infinite product needs a later code with
`k_l < n_l`, which holds for every code of distance at least two; it is stated under that
hypothesis. Documented in `docs/paper-gaps/yamasaki_koashi_general_rate.tex`.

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

end Hamming

end ConcatRate
