/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A threshold for level-dependent concatenation

Nguyen and Pattison (arXiv:2411.03632v2, `magic-states.tex`, Lemma `concat-threshold`, lines
463–493) iterate `W_i(x) = (f(i) W_{i-1}(x))^{g(i)}`, `W_0(x) = x`: the weight enumerator of the
bad fault paths at level `i` of a concatenation whose level `i` code corrects `g(i) - 1` errors
and has `f(i)` as combinatorial factor. If `log f(i) / ∏_{j<i} g(j) = O(i^{-2})`, then
`W_i(x) ≤ (β x)^{∏_{j ≤ i} g(j)}` for one `β > 0` and every `i`.

The proof writes `W_i(x) = (x E_i)^{H_i}` with `H_i = ∏_{j ≤ i} g(j)` and
`E_i = exp (∑_{k ≤ i} log f(k) / H_{k-1})`, and bounds the exponent of `E_i` by the sum of the
absolute values of the terms, which converges.

**Local fix (Nguyen–Pattison, Lemma `concat-threshold`):** the printed lemma states no hypothesis
on `f` and `g` ("such that and consider"); `f > 0` (for `log f(i)`) and `g > 0` (for the real
powers and the quotients) are assumed. The restriction `x ∈ [0, 1)` is not needed. Documented in
`docs/paper-gaps/nguyen_pattison_concat_threshold.tex`.

## Main definitions

* `NPConcat.W f g i x`: the iterate `W_i(x)`.

## Main statements

* `NPConcat.W_eq`: `W_i(x) = (x E_i)^{H_i}`.
* `NPConcat.exists_W_le`: the lemma.
-/

open Finset Filter Asymptotics

namespace NPConcat

/-- The iterate `W_0(x) = x`, `W_i(x) = (f(i) W_{i-1}(x))^{g(i)}` (Nguyen–Pattison,
arXiv:2411.03632v2, Lemma `concat-threshold`). -/
noncomputable def W (f g : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | i + 1, x => (f (i + 1) * W f g i x) ^ g (i + 1)

/-- The exponent `H_i = ∏_{j=1}^{i} g(j)`. -/
noncomputable def H (g : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ Icc 1 i, g j

/-- The term `log f(k) / ∏_{j=1}^{k-1} g(j)` of the hypothesis. -/
noncomputable def term (f g : ℕ → ℝ) (k : ℕ) : ℝ := Real.log (f k) / ∏ j ∈ Ico 1 k, g j

theorem H_succ (g : ℕ → ℝ) (i : ℕ) : H g (i + 1) = H g i * g (i + 1) := by
  rw [H, H, prod_Icc_succ_top (by omega)]

theorem prod_Ico_eq_H (g : ℕ → ℝ) (i : ℕ) : ∏ j ∈ Ico 1 (i + 1), g j = H g i := by
  rw [H, Ico_add_one_right_eq_Icc]

theorem H_pos {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (i : ℕ) : 0 < H g i :=
  prod_pos fun j _ => hg j

/-- `W_i(x) = (x E_i)^{H_i}` with `E_i = exp (∑_{k=1}^{i} log f(k) / H_{k-1})`. -/
theorem W_eq {f g : ℕ → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) {x : ℝ} (hx : 0 ≤ x)
    (i : ℕ) : W f g i x = (x * Real.exp (∑ k ∈ Icc 1 i, term f g k)) ^ H g i := by
  induction i with
  | zero => simp [W, H]
  | succ i ih =>
    have hHi := H_pos hg i
    have hE : 0 ≤ x * Real.exp (∑ k ∈ Icc 1 i, term f g k) := by positivity
    rw [W, ih, sum_Icc_succ_top (by omega), term, prod_Ico_eq_H, H_succ, Real.exp_add,
      ← mul_assoc, Real.mul_rpow hE (Real.exp_pos _).le, ← Real.exp_mul]
    have hlog : Real.log (f (i + 1)) / H g i * (H g i * g (i + 1)) =
        Real.log (f (i + 1)) * g (i + 1) := by
      field_simp
    rw [hlog, ← Real.rpow_def_of_pos (hf _), Real.rpow_mul hE,
      Real.mul_rpow (hf _).le (Real.rpow_nonneg hE _), mul_comm]

/-- **Lemma `concat-threshold`** (Nguyen–Pattison, arXiv:2411.03632v2, `magic-states.tex`,
lines 463–493). If `f, g > 0` and `log f(i) / ∏_{j=1}^{i-1} g(j) = O(i^{-2})`, there is `β > 0`
with `W_i(x) ≤ (β x)^{∏_{j=1}^{i} g(j)}` for every `i` and every `x ≥ 0`. -/
theorem exists_W_le {f g : ℕ → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (hO : (fun i => Real.log (f i) / ∏ j ∈ Ico 1 i, g j) =O[atTop]
      fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) :
    ∃ β > 0, ∀ i x, 0 ≤ x → W f g i x ≤ (β * x) ^ ∏ j ∈ Icc 1 i, g j := by
  have hs : Summable fun k => ‖term f g k‖ :=
    summable_of_isBigO_nat (Real.summable_nat_pow_inv.2 (by norm_num)) hO.norm_left
  refine ⟨Real.exp (∑' k, ‖term f g k‖), Real.exp_pos _, fun i x hx => ?_⟩
  rw [W_eq hf hg hx, ← H]
  refine Real.rpow_le_rpow (by positivity) ?_ (H_pos hg i).le
  rw [mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hx
  calc ∑ k ∈ Icc 1 i, term f g k ≤ ∑ k ∈ Icc 1 i, ‖term f g k‖ :=
        sum_le_sum fun k _ => Real.le_norm_self _
    _ ≤ ∑' k, ‖term f g k‖ := hs.sum_le_tsum _ fun k _ => norm_nonneg _

end NPConcat
