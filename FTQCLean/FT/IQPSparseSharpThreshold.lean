/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPSparseDiagonalPhase
import FTQCLean.FT.IQPSparseDivergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sharp anticoncentration threshold `ℓ = n log n` for sparse random IQP circuits

Hangleiter et al., arXiv:2404.19005, App. *Statistical model for second moment quantities of IQP
circuits*, Theorem `lem:ac` and Corollary `cor:degree-d anticoncentration`.

From the exact second moment (`IQP.Sparse.avgCollisionSparse_eq`),

`χ̄ + 1 = 2^n E ∑_x p(x)² = 2^{-n} ∑_{S ∈ {0,1,2,3}^n} (1 - pqw(S) / binom(n, 2))^ℓ`,

previous modules proved anticoncentration at depth `30 n log (12 n / ε)` (`FT/IQPSparseDepth.lean`)
and necessity of depth `(n/2) log n` (`FT/IQPSparseDivergence.lean`), leaving a `60×` constant gap
and leaving Hangleiter et al.'s threshold `(11/4) n log₂ n ≈ 3.967 n ln n` between the bounds.

This file closes the constant gap completely and establishes the **exact sharp phase transition at
`ℓ_c = n ln n`**:

* **Sharp upper bound (`ℓ ≥ (1 + η) n ln n`, for every `η > 0`).** For `δ ∈ (0, 1)`, set
  `α = δ² / (8 ln (16 / δ²))`. Splitting strings with `pqw(S) > 0` by their most frequent
  non-identity letter `c ∈ {1, 2, 3}` into three regimes — (1) `cnt_c(S) ≥ (1 - δ) n / 2`
  (`pqw(S) ≥ ((1 - δ)/2) n dev_c(S)`); (2) `dev_c(S) ≥ α n` (`cnt_c(S) ≥ dev_c(S) / 2`, so
  `pqw(S) ≥ (α² / 2) n²`); and (3) `cnt_c(S) < (1 - δ) n / 2`, `dev_c(S) < α n`, bounded via
  the bivariate product generating function `∑_S u^{cnt_c(S)} v^{dev_c(S)} = (1 + u + 2v)^n` at
  `u = e^{-δ}`, `v = δ² / 16` — yields the explicit non-asymptotic bound
  (`IQP.Sparse.two_pow_mul_avgCollisionSparse_le_sharp`):
  `2^n E ∑_x p(x)² ≤ 3 - 2/2^n + 3((1 + y)^n - 1) + 2^n e^{-α² ℓ} + 3 e^{-δ²n/8}`,
  with `y = e^{-(1-δ)ℓ/(n-1)}`. Consequently, for every `η > 0` and `ℓ(n) ≥ (1 + η) n ln n`,
  `2^n E ∑_x p(x)² → 3` (`χ̄ → 2`,
  `IQP.Sparse.tendsto_two_pow_mul_avgCollisionSparse_of_gt_one`).
  In particular, this sharpens both `FT/IQPSparseDepth.lean` (`30 n ln n`) and Hangleiter et al.'s
  `(11/4) n log₂ n ≈ 3.967 n ln n`
  (`IQP.Sparse.eventually_two_pow_mul_avgCollisionSparse_le_of_hangleiter_depth`),
  and transfers uniformly to arbitrary additional diagonal phase gates
  (`IQP.Sparse.eventually_two_pow_mul_avgCollisionSparsePhase_le_sharp`) and degree-`d` phase
  polynomials (`IQP.Sparse.eventually_two_pow_mul_avgCollisionSparseWith_le_sharp`).

* **Matching sharp lower bound (`ℓ ≤ (1 - η) n ln n`, for every `η > 0`).** The `6 n` families
  of strings with one minority letter `b ≠ 0` at position `i` and all other `n - 1` letters in
  `{0, c}` (`c ≠ 0, b`) become pairwise disjoint and disjoint from `{pqw = 0}` once restricted to
  `cnt_c(S) ≥ 2`. On each family `pqw(S) = cnt_c(S)` has exact mean `(n - 1) / 2`, so Jensen's
  inequality on `u ↦ u^ℓ` yields for every `n ≥ 2` and every `ℓ`
  (`IQP.Sparse.sharp_lower_bound_pow`, `IQP.Sparse.sharp_lower_bound_exp`):
  `2^n E ∑_x p(x)² ≥ 3 - (6 n² + 2)/2^n + 3 n (1 - 1/n)^ℓ` (and `... + 3 n e^{-ℓ/(n-1)}`).
  Therefore:
  - `2^n E ∑_x p(x)² ≤ 3 + ε` forces `ℓ ≥ (n - 1) ln (3 n / (ε + (6 n² + 2) / 2^n))`
    (`IQP.Sparse.sharp_le_depth_of_two_pow_mul_avgCollisionSparse_le`);
  - for every `η > 0` and `ℓ(n) ≤ (1 - η) n ln n`, `2^n E ∑_x p(x)² → +∞`
    (`IQP.Sparse.tendsto_two_pow_mul_avgCollisionSparse_atTop_of_lt_one`);
  - even right at `ℓ ≤ n ln n`, `2^n E ∑_x p(x)² ≥ 5` (`χ̄ ≥ 4`) eventually
    (`IQP.Sparse.eventually_five_le_at_critical_depth`).
-/

open Finset Filter Topology

namespace IQP

namespace Sparse

variable {n : ℕ}

/-! ### Elementary hyperbolic and exponential inequalities -/

/-- `sinh x ≤ x cosh x` for all `x ≥ 0`. -/
theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t => by
    have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 := h1.sub (Real.hasDerivAt_sinh t)
    convert h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.2 ht0))
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.2 le_rfl) hx hx
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- `cosh x ≤ exp (x² / 2)` for all `x ≥ 0`. -/
theorem cosh_le_exp_half_sq {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hderiv : ∀ t : ℝ,
      HasDerivAt h (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t :=
    fun t => by
      have hsq : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
        have := ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).neg
        convert this using 1
        ring
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2)))
          (Real.exp (-(t ^ 2 / 2)) * (-t)) t := hsq.exp
      have hprod := hexp.mul (Real.hasDerivAt_cosh t)
      convert hprod using 1
      ring
  have hanti : AntitoneOn h (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.2 (sinh_le_mul_cosh ht0)))
  have hx0 : h x ≤ h 0 := hanti (Set.mem_Ici.2 le_rfl) hx hx
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hx0
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hmul : Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) ≤
      Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hx0 hpos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Macroscopic deviation threshold `α(δ) = δ² / (8 log (16 / δ²))` for `δ ∈ (0, 1)`. -/
noncomputable def sharpAlpha (δ : ℝ) : ℝ :=
  δ ^ 2 / (8 * Real.log (16 / δ ^ 2))

theorem sharpAlpha_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < sharpAlpha δ := by
  unfold sharpAlpha
  have hsq : δ ^ 2 < 1 := by nlinarith
  have h16 : (1 : ℝ) < 16 / δ ^ 2 := by
    rw [one_lt_div (by positivity)]
    linarith
  have hlog : 0 < Real.log (16 / δ ^ 2) := Real.log_pos h16
  positivity

/-- Core generating-function contraction for the rare low-majority, small-deviation regime:
for `δ ∈ (0, 1)`, with `u = exp (-δ)` and `v = δ² / 16`,
`(1 + u + 2v) / (2 exp (-δ(1-δ)/2) exp (-δ²/8)) ≤ exp (-δ²/8)`. -/
theorem sharp_ratio_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 + Real.exp (-δ) + 2 * (δ ^ 2 / 16)) /
        (2 * Real.exp (-(δ * (1 - δ) / 2)) * Real.exp (-(δ ^ 2 / 8))) ≤
      Real.exp (-(δ ^ 2 / 8)) := by
  have hu : 0 < Real.exp (-δ) := Real.exp_pos _
  have hcosh : (1 + Real.exp (-δ)) / 2 ≤ Real.exp (-δ / 2 + δ ^ 2 / 8) := by
    have h1 : (1 + Real.exp (-δ)) / 2 = Real.exp (-δ / 2) * Real.cosh (δ / 2) := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
      have ha : -δ / 2 + δ / 2 = 0 := by ring
      have hb : -δ / 2 + -(δ / 2) = -δ := by ring
      rw [ha, hb, Real.exp_zero]
    rw [h1]
    calc Real.exp (-δ / 2) * Real.cosh (δ / 2)
        ≤ Real.exp (-δ / 2) * Real.exp ((δ / 2) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq (by linarith)) (Real.exp_pos _).le
      _ = Real.exp (-δ / 2 + δ ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hadd : 1 + Real.exp (-δ) + 2 * (δ ^ 2 / 16) ≤
      (1 + Real.exp (-δ)) * Real.exp (δ ^ 2 / 8) := by
    have h2 : 1 + δ ^ 2 / 8 ≤ Real.exp (δ ^ 2 / 8) := by
      linarith [Real.add_one_le_exp (δ ^ 2 / 8)]
    have h3 : (1 + Real.exp (-δ)) * (1 + δ ^ 2 / 8) ≤
        (1 + Real.exp (-δ)) * Real.exp (δ ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith [mul_pos hu (show (0 : ℝ) < δ ^ 2 / 8 by positivity)]
  have hden : 0 < 2 * Real.exp (-(δ * (1 - δ) / 2)) * Real.exp (-(δ ^ 2 / 8)) := by positivity
  rw [div_le_iff₀ hden]
  calc 1 + Real.exp (-δ) + 2 * (δ ^ 2 / 16)
      ≤ (1 + Real.exp (-δ)) * Real.exp (δ ^ 2 / 8) := hadd
    _ = 2 * ((1 + Real.exp (-δ)) / 2) * Real.exp (δ ^ 2 / 8) := by ring
    _ ≤ 2 * Real.exp (-δ / 2 + δ ^ 2 / 8) * Real.exp (δ ^ 2 / 8) := by
        gcongr
    _ = Real.exp (-(δ ^ 2 / 8)) *
        (2 * Real.exp (-(δ * (1 - δ) / 2)) * Real.exp (-(δ ^ 2 / 8))) := by
        have hcomb1 : Real.exp (-δ / 2 + δ ^ 2 / 8) * Real.exp (δ ^ 2 / 8) =
            Real.exp (-δ / 2 + δ ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring
        have hcomb2 : Real.exp (-(δ ^ 2 / 8)) *
            (Real.exp (-(δ * (1 - δ) / 2)) * Real.exp (-(δ ^ 2 / 8))) =
            Real.exp (-δ / 2 + δ ^ 2 / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith

/-! ### Bivariate generating function and sharp non-asymptotic upper bound -/

/-- Every string has a non-identity letter `c` with `dev_c(S) ≤ 2 cnt_c(S)`. -/
theorem exists_dev_le_two_mul_cnt (S : Fin n → Fin 4) :
    ∃ c : Fin 4, c ≠ 0 ∧ dev c S ≤ 2 * cnt c S := by
  have hdev1 : dev 1 S = cnt 2 S + cnt 3 S := by
    simp only [dev, cnt, card_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize S i = a; revert a; decide
  have hdev2 : dev 2 S = cnt 1 S + cnt 3 S := by
    simp only [dev, cnt, card_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize S i = a; revert a; decide
  have hdev3 : dev 3 S = cnt 1 S + cnt 2 S := by
    simp only [dev, cnt, card_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize S i = a; revert a; decide
  by_cases h1 : cnt 2 S ≤ cnt 1 S ∧ cnt 3 S ≤ cnt 1 S
  · exact ⟨1, by decide, by omega⟩
  by_cases h2 : cnt 1 S ≤ cnt 2 S ∧ cnt 3 S ≤ cnt 2 S
  · exact ⟨2, by decide, by omega⟩
  exact ⟨3, by decide, by omega⟩

/-- Bivariate product formula over the letters:
`∑_S u^{cnt_c(S)} v^{dev_c(S)} = (1 + u + 2v)^n` for `c ≠ 0`. -/
theorem sum_pow_cnt_mul_pow_dev {c : Fin 4} (hc : c ≠ 0) (u v : ℝ) :
    ∑ S : Fin n → Fin 4, u ^ cnt c S * v ^ dev c S = (1 + u + 2 * v) ^ n := by
  have hterm : ∀ S : Fin n → Fin 4, u ^ cnt c S * v ^ dev c S =
      ∏ i : Fin n, (if S i = c then u else if S i ≠ 0 then v else 1) := by
    intro S
    rw [cnt, dev, pow_card_filter_eq_prod (fun a : Fin 4 => a = c) u S,
      pow_card_filter_eq_prod (fun a : Fin 4 => a ≠ 0 ∧ a ≠ c) v S, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h1 : S i = c
    · simp [h1]
    · by_cases h2 : S i = 0
      · simp [h2]
      · simp [h1, h2]
  simp_rw [hterm]
  have h := sum_prod_letters (n := n)
    (fun a : Fin 4 => if a = c then u else if a ≠ 0 then v else 1)
  rw [h]
  congr 1
  fin_cases c
  · exact absurd rfl hc
  all_goals simp [Fin.sum_univ_four]; ring

/-- **Sharp three-regime termwise bound**: for `n ≥ 2`, `δ ∈ (0, 1)`, `ℓ : ℕ`, and `S`
with `pqw(S) ≠ 0`, splitting into (1) `cnt_c ≥ (1 - δ) n / 2`, (2) `dev_c ≥ α n`, and
(3) the rare low-majority, small-deviation regime bounds `(1 - pqw(S) / binom(n, 2))^ℓ` by a sum
of letterwise product weights. -/
theorem term_le_sharp (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ℓ : ℕ)
    {S : Fin n → Fin 4} (hS : pqw S ≠ 0) :
    (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤
      Real.exp (-(sharpAlpha δ ^ 2 * ℓ)) +
        ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)),
          (Real.exp (-((1 - δ) * ℓ / ((n : ℝ) - 1))) ^ dev c S - 0 ^ dev c S) +
        ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)),
          Real.exp (-δ) ^ cnt c S * (δ ^ 2 / 16) ^ dev c S /
            (Real.exp (-(δ * ((1 - δ) * n / 2))) * Real.exp (-(δ ^ 2 / 8 * n))) := by
  set α := sharpAlpha δ with hαdef
  set y := Real.exp (-((1 - δ) * ℓ / ((n : ℝ) - 1))) with hydef
  set u := Real.exp (-δ) with hudef
  set v := δ ^ 2 / 16 with hvdef
  set D := Real.exp (-(δ * ((1 - δ) * n / 2))) * Real.exp (-(δ ^ 2 / 8 * n)) with hDdef
  have hC : (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hCpos : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : (pqw S : ℝ) ≤ n.choose 2 := by
    rw [← card_pair, pqw, ← Finset.card_univ]
    exact_mod_cast card_filter_le _ _
  have hb0 : 0 ≤ 1 - (pqw S : ℝ) / n.choose 2 := by
    rw [sub_nonneg, div_le_one hCpos]; exact hle
  have hb1 : 1 - (pqw S : ℝ) / n.choose 2 ≤ 1 := by
    have : 0 ≤ (pqw S : ℝ) / n.choose 2 := by positivity
    linarith
  have hsum1 : 0 ≤ ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c S - 0 ^ dev c S) :=
    sum_nonneg fun c _ => pow_sub_zero_pow_nonneg (Real.exp_pos _).le _
  have hDpos : 0 < D := by positivity
  have hsum2 : 0 ≤ ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), u ^ cnt c S * v ^ dev c S / D :=
    sum_nonneg fun c _ => by positivity
  have hexp0 : 0 ≤ Real.exp (-(α ^ 2 * ℓ)) := (Real.exp_pos _).le
  obtain ⟨c, hc, hmaj⟩ := exists_dev_le_two_mul_cnt S
  have hdev : dev c S ≠ 0 := fun h => hS (pqw_eq_zero_of_dev_eq_zero h)
  have hmem : c ∈ ({1, 2, 3} : Finset (Fin 4)) := by
    have h3 : ∀ c : Fin 4, c ≠ 0 → c ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
    exact h3 c hc
  have hpqw_prod : ((cnt c S : ℕ) : ℝ) * (dev c S : ℕ) ≤ pqw S := by
    exact_mod_cast cnt_mul_dev_le_pqw hc S
  -- Case 1: typical majority `cnt_c(S) ≥ (1 - δ) n / 2`
  by_cases h1 : (1 - δ) * n / 2 ≤ cnt c S
  · have hratio : (1 - δ) * dev c S / ((n : ℝ) - 1) ≤ (pqw S : ℝ) / n.choose 2 := by
      rw [hC, div_le_div_iff₀ hn1 (by positivity)]
      have hmul : (1 - δ) * n / 2 * dev c S ≤ (cnt c S : ℝ) * dev c S :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      nlinarith
    have hkey : (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤ y ^ dev c S := by
      calc (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ
          ≤ Real.exp (-((pqw S : ℝ) / n.choose 2)) ^ ℓ :=
            pow_le_pow_left₀ hb0 (Real.one_sub_le_exp_neg _) ℓ
        _ = Real.exp (-(ℓ * ((pqw S : ℝ) / n.choose 2))) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-(ℓ * ((1 - δ) * dev c S / ((n : ℝ) - 1)))) := by
            apply Real.exp_le_exp.2
            have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
            nlinarith [mul_le_mul_of_nonneg_left hratio hl]
        _ = y ^ dev c S := by
            rw [hydef, ← Real.exp_natCast_mul]; congr 1; ring
    have hone : y ^ dev c S - 0 ^ dev c S ≤
        ∑ c' ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c' S - 0 ^ dev c' S) :=
      single_le_sum (f := fun c' => y ^ dev c' S - 0 ^ dev c' S)
        (fun c' _ => pow_sub_zero_pow_nonneg (Real.exp_pos _).le _) hmem
    rw [zero_pow hdev, sub_zero] at hone
    linarith
  -- Case 2: macroscopic deviation `dev_c(S) ≥ α n`
  · by_cases h2 : α * n ≤ dev c S
    · have hαpos : 0 < α := sharpAlpha_pos hδ0 hδ1
      have hcnt_ge : α * n / 2 ≤ cnt c S := by
        have hmaj' : (dev c S : ℝ) ≤ 2 * cnt c S := by exact_mod_cast hmaj
        linarith
      have hratio : α ^ 2 ≤ (pqw S : ℝ) / n.choose 2 := by
        rw [le_div_iff₀ hCpos, hC]
        have hprod : (α * n / 2) * (α * n) ≤ (cnt c S : ℝ) * dev c S :=
          mul_le_mul hcnt_ge h2 (by positivity) (Nat.cast_nonneg _)
        have hC_le : n * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
        have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
        nlinarith
      have hkey : (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤ Real.exp (-(α ^ 2 * ℓ)) := by
        calc (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ
            ≤ Real.exp (-((pqw S : ℝ) / n.choose 2)) ^ ℓ :=
              pow_le_pow_left₀ hb0 (Real.one_sub_le_exp_neg _) ℓ
          _ = Real.exp (-(ℓ * ((pqw S : ℝ) / n.choose 2))) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ Real.exp (-(α ^ 2 * ℓ)) := by
              apply Real.exp_le_exp.2
              have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
              nlinarith [mul_le_mul_of_nonneg_left hratio hl]
      linarith
    -- Case 3: rare low-majority and small-deviation regime
    · push Not at h1 h2
      have hT : 0 < Real.log (16 / δ ^ 2) := by
        have hsq : δ ^ 2 < 1 := by nlinarith
        have h16 : (1 : ℝ) < 16 / δ ^ 2 := by rw [one_lt_div (by positivity)]; linarith
        exact Real.log_pos h16
      have hv_eq : v = Real.exp (-Real.log (16 / δ ^ 2)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, hvdef]
      have hu_ge : Real.exp (-(δ * ((1 - δ) * n / 2))) ≤ u ^ cnt c S := by
        rw [hudef, ← Real.exp_natCast_mul]
        apply Real.exp_le_exp.2
        nlinarith
      have hv_ge : Real.exp (-(δ ^ 2 / 8 * n)) ≤ v ^ dev c S := by
        rw [hv_eq, ← Real.exp_natCast_mul]
        apply Real.exp_le_exp.2
        have hαT : α * Real.log (16 / δ ^ 2) = δ ^ 2 / 8 := by
          rw [hαdef, sharpAlpha]
          field_simp [hT.ne']
        have hmul :
            (dev c S : ℝ) * Real.log (16 / δ ^ 2) ≤ (α * n) * Real.log (16 / δ ^ 2) :=
          mul_le_mul_of_nonneg_right h2.le hT.le
        have : (α * n) * Real.log (16 / δ ^ 2) = δ ^ 2 / 8 * n := by
          calc (α * n) * Real.log (16 / δ ^ 2) = (α * Real.log (16 / δ ^ 2)) * n := by ring
            _ = δ ^ 2 / 8 * n := by rw [hαT]
        linarith
      have hge1 : 1 ≤ u ^ cnt c S * v ^ dev c S / D := by
        rw [one_le_div hDpos, hDdef]
        exact mul_le_mul hu_ge hv_ge (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)
      have hone : u ^ cnt c S * v ^ dev c S / D ≤
          ∑ c' ∈ ({1, 2, 3} : Finset (Fin 4)), u ^ cnt c' S * v ^ dev c' S / D :=
        single_le_sum (f := fun c' => u ^ cnt c' S * v ^ dev c' S / D)
          (fun c' _ => by positivity) hmem
      have hle1 : (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤ 1 := pow_le_one₀ hb0 hb1
      linarith

/-- **Master non-asymptotic sharp upper bound** (arXiv:2404.19005, Theorem `lem:ac`, sharpened
to the exact threshold constant `1`): for every `n ≥ 2`, `δ ∈ (0, 1)`, and `ℓ : ℕ`,
`2^n E ∑_x p(x)² ≤ 3 - 2/2^n + 3((1 + y)^n - 1) + 2^n e^{-α² ℓ} + 3 e^{-δ² n/8}`
with `y = e^{-(1-δ)ℓ/(n-1)}` and `α = sharpAlpha δ`. -/
theorem two_pow_mul_avgCollisionSparse_le_sharp (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ℓ : ℕ) :
    2 ^ n * avgCollisionSparse n ℓ ≤
      3 - 2 / 2 ^ n +
        3 * ((1 + Real.exp (-((1 - δ) * ℓ / ((n : ℝ) - 1)))) ^ n - 1) +
        2 ^ n * Real.exp (-(sharpAlpha δ ^ 2 * ℓ)) +
        3 * Real.exp (-(δ ^ 2 / 8 * n)) := by
  set α := sharpAlpha δ with hαdef
  set y := Real.exp (-((1 - δ) * ℓ / ((n : ℝ) - 1))) with hydef
  set u := Real.exp (-δ) with hudef
  set v := δ ^ 2 / 16 with hvdef
  set D := Real.exp (-(δ * ((1 - δ) * n / 2))) * Real.exp (-(δ ^ 2 / 8 * n)) with hDdef
  set g : (Fin n → Fin 4) → ℝ := fun S =>
    Real.exp (-(α ^ 2 * ℓ)) +
      ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c S - 0 ^ dev c S) +
      ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), u ^ cnt c S * v ^ dev c S / D with hgdef
  have hg0 : ∀ S, 0 ≤ g S := fun S => by
    have h1 : 0 ≤ ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c S - 0 ^ dev c S) :=
      sum_nonneg fun c _ => pow_sub_zero_pow_nonneg (Real.exp_pos _).le _
    have h2 : 0 ≤ ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), u ^ cnt c S * v ^ dev c S / D :=
      sum_nonneg fun c _ => by positivity
    have h3 : 0 ≤ Real.exp (-(α ^ 2 * ℓ)) := (Real.exp_pos _).le
    simp only [hgdef]; linarith
  have hsum_le : ∑ S : Fin n → Fin 4, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤
      (3 * 2 ^ n - 2) + ∑ S : Fin n → Fin 4, g S := by
    rw [← sum_filter_add_sum_filter_not univ (fun S : Fin n → Fin 4 => pqw S = 0)]
    have h0 : ∑ S ∈ univ.filter (fun S : Fin n → Fin 4 => pqw S = 0),
        (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ = 3 * 2 ^ n - 2 := by
      have h1 : ∀ S ∈ univ.filter (fun S : Fin n → Fin 4 => pqw S = 0),
          (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ = 1 := fun S hS => by
        rw [(mem_filter.1 hS).2]; simp
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_pqw_eq_zero]
      have h2 : 2 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
      rw [Nat.cast_sub h2]; norm_num
    have h1 : ∑ S ∈ univ.filter (fun S : Fin n → Fin 4 => ¬ pqw S = 0),
        (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤ ∑ S, g S :=
      (sum_le_sum fun S hS => term_le_sharp hn hδ0 hδ1 ℓ (mem_filter.1 hS).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => hg0 S)
    linarith
  have hsum_g : ∑ S : Fin n → Fin 4, g S =
      4 ^ n * Real.exp (-(α ^ 2 * ℓ)) +
        3 * ((2 + 2 * y) ^ n - 2 ^ n) +
        3 * ((1 + u + 2 * v) ^ n / D) := by
    simp only [hgdef]
    rw [sum_add_distrib, sum_add_distrib]
    have hA : ∑ _S : Fin n → Fin 4, Real.exp (-(α ^ 2 * ℓ)) =
        4 ^ n * Real.exp (-(α ^ 2 * ℓ)) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      norm_cast
    have hB : ∑ S : Fin n → Fin 4, ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)),
        (y ^ dev c S - 0 ^ dev c S) = 3 * ((2 + 2 * y) ^ n - 2 ^ n) := by
      rw [sum_comm]
      have h3 : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)),
          ∑ S : Fin n → Fin 4, (y ^ dev c S - 0 ^ dev c S) = (2 + 2 * y) ^ n - 2 ^ n := by
        intro c hc
        have hc0 : c ≠ 0 := by
          have h4 : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)), c ≠ 0 := by decide
          exact h4 c hc
        rw [sum_sub_distrib, sum_pow_dev hc0, sum_pow_dev hc0]
        norm_num
      rw [sum_congr rfl h3, sum_const]; simp
    have hC : ∑ S : Fin n → Fin 4, ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)),
        u ^ cnt c S * v ^ dev c S / D = 3 * ((1 + u + 2 * v) ^ n / D) := by
      rw [sum_comm]
      have h3 : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)),
          ∑ S : Fin n → Fin 4, u ^ cnt c S * v ^ dev c S / D = (1 + u + 2 * v) ^ n / D := by
        intro c hc
        have hc0 : c ≠ 0 := by
          have h4 : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)), c ≠ 0 := by decide
          exact h4 c hc
        rw [← Finset.sum_div, sum_pow_cnt_mul_pow_dev hc0]
      rw [sum_congr rfl h3, sum_const]; simp
    rw [hA, hB, hC]
  have hterm3 : ((2 : ℝ) ^ n)⁻¹ * (3 * ((1 + u + 2 * v) ^ n / D)) ≤
      3 * Real.exp (-(δ ^ 2 / 8 * n)) := by
    have hDpow : 2 ^ n * D =
        (2 * Real.exp (-(δ * (1 - δ) / 2)) * Real.exp (-(δ ^ 2 / 8))) ^ n := by
      rw [hDdef, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_assoc]
      congr 1; congr 1
      · congr 1; ring
      · congr 1; ring
    have heq : ((2 : ℝ) ^ n)⁻¹ * (3 * ((1 + u + 2 * v) ^ n / D)) =
        3 * ((1 + u + 2 * v) /
          (2 * Real.exp (-(δ * (1 - δ) / 2)) * Real.exp (-(δ ^ 2 / 8)))) ^ n := by
      rw [div_pow, ← hDpow]
      have h2pos : (0 : ℝ) < 2 ^ n := by positivity
      have hDpos : 0 < D := by positivity
      field_simp
    rw [heq]
    have hpow := pow_le_pow_left₀ (by positivity) (sharp_ratio_le hδ0 hδ1) n
    have hexp_n : Real.exp (-(δ ^ 2 / 8)) ^ n = Real.exp (-(δ ^ 2 / 8 * n)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hexp_n] at hpow
    linarith
  rw [avgCollisionSparse_eq ℓ hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans_eq (by rw [hsum_g])) (inv_nonneg.2 h2pos.le)
  have hsplit : ((2 : ℝ) ^ n)⁻¹ * ((3 * 2 ^ n - 2) +
      (4 ^ n * Real.exp (-(α ^ 2 * ℓ)) + 3 * ((2 + 2 * y) ^ n - 2 ^ n) +
        3 * ((1 + u + 2 * v) ^ n / D))) =
      3 - 2 / 2 ^ n + 3 * ((1 + y) ^ n - 1) + 2 ^ n * Real.exp (-(α ^ 2 * ℓ)) +
        ((2 : ℝ) ^ n)⁻¹ * (3 * ((1 + u + 2 * v) ^ n / D)) := by
    have e1 : (2 + 2 * y) ^ n = 2 ^ n * (1 + y) ^ n := by rw [← mul_pow]; ring
    have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [e1, e4]
    field_simp
    ring
  rw [hsplit] at hmul
  linarith

/-! ### Sharp asymptotic anticoncentration for every `ℓ ≥ (1 + η) n log n` -/

/-- **Sharp anticoncentration above `n log n`** (arXiv:2404.19005, Theorem `lem:ac`, sharpened
from `(11/4) n log₂ n` and `30 n log n` down to `(1 + η) n log n` for every `η > 0`):
for every `η > 0` and every `ε > 0`, there is `N` such that for all `n ≥ N` and all
`ℓ ≥ (1 + η) n log n`, `2^n E ∑_x p(x)² ≤ 3 + ε` (i.e. `χ̄ ≤ 2 + ε`). -/
theorem eventually_two_pow_mul_avgCollisionSparse_le_sharp {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ : ℕ, (1 + η) * n * Real.log n ≤ ℓ →
      2 ^ n * avgCollisionSparse n ℓ ≤ 3 + ε := by
  set δ := η / (2 * (1 + η)) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδdef, div_lt_one (by positivity)]; linarith
  have h1d : (1 - δ) * (1 + η) = 1 + η / 2 := by
    rw [hδdef]; field_simp; ring
  set α := sharpAlpha δ with hαdef
  have hαpos : 0 < α := sharpAlpha_pos hδ0 hδ1
  -- Term 1: `exp (-(η/2 * log n)) ≤ min (ε / 18) 1` eventually
  have hT1 : ∀ᶠ n : ℕ in atTop, Real.exp (-(η / 2 * Real.log n)) ≤ min (ε / 18) 1 := by
    have harg : Tendsto (fun n : ℕ => -(η / 2 * Real.log n)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by positivity)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact (Real.tendsto_exp_atBot.comp harg).eventually
      (Iic_mem_nhds (lt_min (by positivity) zero_lt_one))
  -- Term 2: `α² (1 + η) log n ≥ log 4` eventually, so `2^n e^{-α² ℓ} ≤ (1/2)^n → 0`
  have hT2a : ∀ᶠ n : ℕ in atTop, Real.log 4 ≤ α ^ 2 * (1 + η) * Real.log n := by
    have hlim : Tendsto (fun n : ℕ => α ^ 2 * (1 + η) * Real.log n) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact hlim.eventually (eventually_ge_atTop (Real.log 4))
  have hT2b : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n ≤ ε / 3 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (Iic_mem_nhds (by positivity))
  -- Term 3: `3 e^{-δ² n / 8} ≤ ε / 3` eventually
  have hT3 : ∀ᶠ n : ℕ in atTop, 3 * Real.exp (-(δ ^ 2 / 8 * n)) ≤ ε / 3 := by
    have hlim : Tendsto (fun n : ℕ => 3 * Real.exp (-(δ ^ 2 / 8 * n))) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ => -(δ ^ 2 / 8 * (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 3
    exact hlim.eventually (Iic_mem_nhds (by positivity))
  have hall := (((hT1.and hT2a).and hT2b).and hT3).and (eventually_ge_atTop 2)
  rw [eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn ℓ hℓ => ?_⟩
  obtain ⟨⟨⟨⟨ht1, ht2a⟩, ht2b⟩, ht3⟩, hn2⟩ := hN n hn
  have hbound := two_pow_mul_avgCollisionSparse_le_sharp hn2 hδ0 hδ1 ℓ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  -- Bound term 1: `3 ((1 + y)^n - 1) ≤ ε / 3`
  set y := Real.exp (-((1 - δ) * ℓ / ((n : ℝ) - 1))) with hydef
  have hny : (n : ℝ) * y ≤ min (ε / 18) 1 := by
    have hexp_ge : (1 + η / 2) * Real.log n ≤ (1 - δ) * ℓ / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hn1]
      have h1 : (1 - δ) * ((1 + η) * n * Real.log n) ≤ (1 - δ) * ℓ :=
        mul_le_mul_of_nonneg_left hℓ (by linarith)
      have h2 : (1 + η / 2) * Real.log n * ((n : ℝ) - 1) ≤ (1 + η / 2) * n * Real.log n := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + η / 2 by positivity) hlog_nonneg]
      have h3 : (1 - δ) * ((1 + η) * n * Real.log n) = (1 + η / 2) * n * Real.log n := by
        calc (1 - δ) * ((1 + η) * n * Real.log n)
            = ((1 - δ) * (1 + η)) * n * Real.log n := by ring
          _ = (1 + η / 2) * n * Real.log n := by rw [h1d]
      linarith
    have hy_le : y ≤ Real.exp (-((1 + η / 2) * Real.log n)) := by
      rw [hydef]
      exact Real.exp_le_exp.2 (by linarith)
    have hny_eq : (n : ℝ) * Real.exp (-((1 + η / 2) * Real.log n)) =
        Real.exp (-(η / 2 * Real.log n)) := by
      conv_lhs => arg 1; rw [← Real.exp_log hn0]
      rw [← Real.exp_add]
      congr 1; ring
    calc (n : ℝ) * y ≤ (n : ℝ) * Real.exp (-((1 + η / 2) * Real.log n)) :=
          mul_le_mul_of_nonneg_left hy_le hn0.le
      _ = Real.exp (-(η / 2 * Real.log n)) := hny_eq
      _ ≤ min (ε / 18) 1 := ht1
  have hterm1 : 3 * ((1 + y) ^ n - 1) ≤ ε / 3 := by
    have hy0 : 0 ≤ y := (Real.exp_pos _).le
    have hny0 : 0 ≤ (n : ℝ) * y := by positivity
    have hpow : (1 + y) ^ n ≤ Real.exp (n * y) := by
      calc (1 + y) ^ n ≤ Real.exp y ^ n :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) n
        _ = Real.exp (n * y) := by rw [← Real.exp_natCast_mul]
    have habs : |(n : ℝ) * y| ≤ 1 := by
      rw [abs_of_nonneg hny0]; exact hny.trans (min_le_right _ _)
    have hexp := Real.abs_exp_sub_one_le habs
    rw [abs_of_nonneg hny0] at hexp
    have hsub : Real.exp (n * y) - 1 ≤ 2 * (n * y) := by
      linarith [le_abs_self (Real.exp (n * y) - 1)]
    have hny_eps : (n : ℝ) * y ≤ ε / 18 := hny.trans (min_le_left _ _)
    linarith
  -- Bound term 2: `2^n e^{-α² ℓ} ≤ (1/2)^n ≤ ε / 3`
  have hterm2 : 2 ^ n * Real.exp (-(α ^ 2 * ℓ)) ≤ ε / 3 := by
    have hle4 : (n : ℝ) * Real.log 4 ≤ α ^ 2 * ℓ := by
      have h1 : α ^ 2 * ((1 + η) * n * Real.log n) ≤ α ^ 2 * ℓ :=
        mul_le_mul_of_nonneg_left hℓ (sq_nonneg α)
      have h2 : (n : ℝ) * Real.log 4 ≤ (n : ℝ) * (α ^ 2 * (1 + η) * Real.log n) :=
        mul_le_mul_of_nonneg_left ht2a hn0.le
      nlinarith
    have hexp4 : Real.exp (-(α ^ 2 * ℓ)) ≤ ((4 : ℝ) ^ n)⁻¹ := by
      calc Real.exp (-(α ^ 2 * ℓ)) ≤ Real.exp (-((n : ℝ) * Real.log 4)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp (Real.log 4) ^ n)⁻¹ := by
            rw [Real.exp_neg, ← Real.exp_natCast_mul]
        _ = ((4 : ℝ) ^ n)⁻¹ := by rw [Real.exp_log (by norm_num)]
    have h24 : (2 : ℝ) ^ n * ((4 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := by
      have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      rw [h4, one_div, inv_pow]
      have h2p : (0 : ℝ) < 2 ^ n := by positivity
      field_simp
    calc (2 : ℝ) ^ n * Real.exp (-(α ^ 2 * ℓ))
        ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ n)⁻¹ := mul_le_mul_of_nonneg_left hexp4 (by positivity)
      _ = (1 / 2 : ℝ) ^ n := h24
      _ ≤ ε / 3 := ht2b
  have h2n : 0 ≤ 2 / (2 : ℝ) ^ n := by positivity
  linarith

/-- **Exact convergence to `χ̄ = 2` above the threshold `ℓ = n log n`**: for every `η > 0` and
every depth sequence with `ℓ(n) ≥ (1 + η) n log n` eventually, `2^n E ∑_x p(x)² → 3`. -/
theorem tendsto_two_pow_mul_avgCollisionSparse_of_gt_one {η : ℝ} (hη : 0 < η)
    {ℓ : ℕ → ℕ} (hℓ : ∀ᶠ (n : ℕ) in atTop, (1 + η) * n * Real.log n ≤ ℓ n) :
    Tendsto (fun n => 2 ^ n * avgCollisionSparse n (ℓ n)) atTop (𝓝 3) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_two_pow_mul_avgCollisionSparse_le_sharp hη (half_pos hε)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 / (2 : ℝ) ^ n < ε := by
    have hlim : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul 2
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn
    simpa [div_eq_mul_inv, one_div, inv_pow] using hn
  have hall := ((hℓ.and h2).and (eventually_ge_atTop (max N₁ 2)))
  rw [eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hℓn, h2n⟩, hnN⟩ := hN n hn
  have hup := hN₁ n (le_trans (le_max_left _ _) hnN) (ℓ n) hℓn
  have hlo := three_sub_le_two_pow_mul_avgCollisionSparse (ℓ n) (le_trans (le_max_right _ _) hnN)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Beating Hangleiter et al.'s `(11/4) n log₂ n` threshold** (arXiv:2404.19005, Theorem
`lem:ac`, first conclusion, sharp constant): for every `ε > 0`, `2^n E ∑_x p(x)² ≤ 3 + ε` for
all sufficiently large `n` and all `ℓ ≥ (11 / 4) n log₂ n`. -/
theorem eventually_two_pow_mul_avgCollisionSparse_le_of_hangleiter_depth {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ : ℕ, (11 / 4 : ℝ) * n * Real.logb 2 n ≤ ℓ →
      2 ^ n * avgCollisionSparse n ℓ ≤ 3 + ε := by
  obtain ⟨N, hN⟩ := eventually_two_pow_mul_avgCollisionSparse_le_sharp (η := 1) zero_lt_one hε
  refine ⟨max N 1, fun n hn ℓ hℓ => hN n (le_trans (le_max_left _ _) hn) ℓ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.exp_one_gt_d9
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  have hlogn : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlogb : Real.log n ≤ Real.logb 2 n := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  calc (1 + 1 : ℝ) * n * Real.log n ≤ (11 / 4 : ℝ) * n * Real.log n := by
        nlinarith [mul_nonneg hn0 hlogn]
    _ ≤ (11 / 4 : ℝ) * n * Real.logb 2 n := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 11 / 4 by norm_num) hn0]
    _ ≤ ℓ := hℓ

/-- **Sharp anticoncentration with arbitrary additional diagonal phase gates** (arXiv:2404.19005,
Corollary `cor:degree-d anticoncentration`, sharpened to `(1 + η) n log n` for every `η > 0`):
uniformly over all diagonal phase functions `θ` with `‖θ z‖ ≤ 1`,
`2^n E ∑_x p_θ(x)² ≤ 3 + ε` for all `n ≥ N` and `ℓ ≥ (1 + η) n log n`. -/
theorem eventually_two_pow_mul_avgCollisionSparsePhase_le_sharp {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ : ℕ, (1 + η) * n * Real.log n ≤ ℓ →
      ∀ θ : (Fin n → F2) → ℂ, (∀ z, ‖θ z‖ ≤ 1) →
        2 ^ n * avgCollisionSparsePhase θ ℓ ≤ 3 + ε := by
  obtain ⟨N, hN⟩ := eventually_two_pow_mul_avgCollisionSparse_le_sharp hη hε
  refine ⟨N, fun n hn ℓ hℓ θ hθ => ?_⟩
  exact (mul_le_mul_of_nonneg_left (avgCollisionSparsePhase_le hθ ℓ) (by positivity)).trans
    (hN n hn ℓ hℓ)

/-- **Sharp anticoncentration with arbitrary additional degree-`d` phase polynomials**
(arXiv:2404.19005, Corollary `cor:degree-d anticoncentration`, sharpened to `(1 + η) n log n`):
uniformly over all `g : (Fin n → F2) → F2`, `2^n E ∑_x p_g(x)² ≤ 3 + ε` for `n ≥ N` and
`ℓ ≥ (1 + η) n log n`. -/
theorem eventually_two_pow_mul_avgCollisionSparseWith_le_sharp {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ : ℕ, (1 + η) * n * Real.log n ≤ ℓ →
      ∀ g : (Fin n → F2) → F2, 2 ^ n * avgCollisionSparseWith g ℓ ≤ 3 + ε := by
  obtain ⟨N, hN⟩ := eventually_two_pow_mul_avgCollisionSparse_le_sharp hη hε
  refine ⟨N, fun n hn ℓ hℓ g => ?_⟩
  exact (mul_le_mul_of_nonneg_left (avgCollisionSparseWith_le g ℓ) (by positivity)).trans
    (hN n hn ℓ hℓ)

/-! ### Matching sharp lower bound at `ℓ = n log n` via Jensen's inequality -/

/-- The `6` ordered pairs `(c, b)` of distinct non-identity letters in `Fin 4`. -/
private def nonZeroDistinctPairs : Finset (Fin 4 × Fin 4) :=
  univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2

private theorem card_nonZeroDistinctPairs : #nonZeroDistinctPairs = 6 := by decide

/-- Strings with letter `b` at position `i` and letters in `{0, c}` at all other positions. -/
private def singleMinority (c b : Fin 4) (i : Fin n) : Finset (Fin n → Fin 4) :=
  Fintype.piFinset fun j => if j = i then ({b} : Finset (Fin 4)) else {0, c}

private theorem mem_singleMinority {c b : Fin 4} {i : Fin n} {S : Fin n → Fin 4} :
    S ∈ singleMinority c b i ↔ S i = b ∧ ∀ j, j ≠ i → S j = 0 ∨ S j = c := by
  rw [singleMinority, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h i, fun j hj => ?_⟩
    simpa [hj] using h j
  · rintro ⟨hi, hj⟩ j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji, hj j hji]

private theorem card_singleMinority {c : Fin 4} (hc : c ≠ 0) (b : Fin 4) (i : Fin n) :
    #(singleMinority c b i) = 2 ^ (n - 1) := by
  rw [singleMinority, Fintype.card_piFinset]
  have h : ∀ j : Fin n, #(if j = i then ({b} : Finset (Fin 4)) else {0, c}) =
      if j = i then 1 else 2 := fun j => by
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, Finset.card_pair hc.symm]
  simp_rw [h]
  rw [prod_ite, prod_const_one, prod_const, one_mul, filter_not,
    card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
  have hsing : (univ.filter fun j : Fin n => j = i) = {i} := by ext j; simp
  rw [hsing, card_singleton]

/-- On `singleMinority c b i`, `pqw(S) ≤ cnt_c(S)`. -/
private theorem pqw_le_cnt_of_mem_singleMinority {c b : Fin 4}
    {i : Fin n} {S : Fin n → Fin 4} (hS : S ∈ singleMinority c b i) :
    pqw S ≤ cnt c S := by
  obtain ⟨hSi, hrest⟩ := mem_singleMinority.1 hS
  have hone : ∀ x y : Fin n, S x ≠ 0 → S y ≠ 0 → S x ≠ S y → x = i ∨ y = i := by
    intro x y hx hy hxy
    by_contra h
    rw [not_or] at h
    rcases hrest x h.1 with ex | ex
    · exact hx ex
    rcases hrest y h.2 with ey | ey
    · exact hy ey
    · exact hxy (ex.trans ey.symm)
  have hpair : ∀ x y : Fin n, S x ≠ 0 → S y ≠ 0 → S x ≠ S y → x = i → S y = c := by
    intro x y _ hy hxy hxi
    have hyi : y ≠ i := by rintro rfl; exact hxy (congrArg S hxi)
    rcases hrest y hyi with ey | ey
    · exact absurd ey hy
    · exact ey
  rw [pqw, cnt]
  refine card_le_card_of_injOn (fun p => if p.val.1 = i then p.val.2 else p.val.1) ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨a1, a2, a3⟩ := hp
    split_ifs with h
    · exact hpair _ _ a1 a2 a3 h
    · rcases hone _ _ a1 a2 a3 with h' | h'
      · exact absurd h' h
      · exact hpair _ _ a2 a1 (Ne.symm a3) h'
  · intro p hp q hq h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have op := hone _ _ hp.1 hp.2.1 hp.2.2
    have oq := hone _ _ hq.1 hq.2.1 hq.2.2
    have lp := Fin.lt_def.1 p.property
    have lq := Fin.lt_def.1 q.property
    simp only at h
    rw [Fin.ext_iff] at op oq
    split_ifs at h with h1 h2 h2 <;> rw [Fin.ext_iff] at h h1 h2 <;>
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega

/-- Exact sum of `cnt_c(S)` over `singleMinority c b i`:
`2 * ∑ S ∈ singleMinority c b i, cnt c S = (n - 1) * 2^(n - 1)`. -/
private theorem two_mul_sum_cnt_singleMinority {c b : Fin 4} (hc : c ≠ 0) (hcb : c ≠ b)
    (i : Fin n) :
    2 * ∑ S ∈ singleMinority c b i, cnt c S = (n - 1) * 2 ^ (n - 1) := by
  let flip : (Fin n → Fin 4) → (Fin n → Fin 4) := fun S j =>
    if j = i then S j else if S j = 0 then c else 0
  have hmem : ∀ S ∈ singleMinority c b i, flip S ∈ singleMinority c b i := by
    intro S hS
    obtain ⟨hSi, hrest⟩ := mem_singleMinority.1 hS
    refine mem_singleMinority.2 ⟨by simp [flip, hSi], fun j hj => ?_⟩
    simp only [flip, hj, ↓reduceIte]
    split_ifs <;> simp
  have hinv : ∀ S ∈ singleMinority c b i, flip (flip S) = S := by
    intro S hS
    obtain ⟨_, hrest⟩ := mem_singleMinority.1 hS
    funext j
    by_cases hj : j = i
    · simp [flip, hj]
    · simp only [flip, hj, ↓reduceIte]
      rcases hrest j hj with h0 | h1
      · simp [h0, hc]
      · simp [h1, hc]
  have hpair : ∀ S ∈ singleMinority c b i, cnt c S + cnt c (flip S) = n - 1 := by
    intro S hS
    obtain ⟨hSi, hrest⟩ := mem_singleMinority.1 hS
    simp only [cnt, card_filter]
    rw [← sum_add_distrib]
    have hpt : ∀ j : Fin n,
        (if S j = c then 1 else 0) + (if flip S j = c then 1 else 0) =
          if j = i then 0 else 1 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [flip, hSi, hcb.symm]
      · simp only [flip, hj, ↓reduceIte]
        rcases hrest j hj with h0 | h1
        · simp [h0, hc.symm]
        · simp [h1, hc, hc.symm]
    simp_rw [hpt]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, filter_not,
      card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
    have hsing : (univ.filter fun j : Fin n => j = i) = {i} := by ext j; simp
    rw [hsing, card_singleton]
  have hbij : ∑ S ∈ singleMinority c b i, cnt c (flip S) =
      ∑ S ∈ singleMinority c b i, cnt c S := by
    refine sum_bij (fun S _ => flip S) hmem ?_ ?_ (fun _ _ => rfl)
    · intro S hS T hT h
      have := congrArg flip h
      rwa [hinv S hS, hinv T hT] at this
    · intro S hS
      exact ⟨flip S, hmem S hS, hinv S hS⟩
  calc 2 * ∑ S ∈ singleMinority c b i, cnt c S
      = ∑ S ∈ singleMinority c b i, cnt c S +
          ∑ S ∈ singleMinority c b i, cnt c (flip S) := by
        rw [hbij]; ring
    _ = ∑ S ∈ singleMinority c b i, (cnt c S + cnt c (flip S)) := (sum_add_distrib).symm
    _ = ∑ _S ∈ singleMinority c b i, (n - 1) := sum_congr rfl hpair
    _ = (n - 1) * 2 ^ (n - 1) := by
        rw [sum_const, smul_eq_mul, card_singleMinority hc, mul_comm]

/-- At most `n` strings in `singleMinority c b i` have `cnt_c(S) < 2`. -/
private theorem card_filter_cnt_lt_two_le {c b : Fin 4} (hcb : c ≠ b) (i : Fin n) :
    #((singleMinority c b i).filter fun S => cnt c S < 2) ≤ n := by
  classical
  let f : (Fin n → Fin 4) → Fin n := fun S =>
    if h : ∃ j : Fin n, S j = c then Classical.choose h else i
  refine (card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro S hS T hT hEq
  simp only [coe_filter, Set.mem_ofPred_eq] at hS hT
  obtain ⟨hSm, hSc⟩ := hS
  obtain ⟨hTm, hTc⟩ := hT
  obtain ⟨hSi, hSrest⟩ := mem_singleMinority.1 hSm
  obtain ⟨hTi, hTrest⟩ := mem_singleMinority.1 hTm
  have uniq : ∀ (U : Fin n → Fin 4), cnt c U < 2 →
      ∀ x y : Fin n, U x = c → U y = c → x = y := by
    intro U hU x y hx hy
    by_contra hxy
    have hsub : ({x, y} : Finset (Fin n)) ⊆ univ.filter (fun j => U j = c) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      simp only [mem_filter, mem_univ, true_and]
      rcases hk with rfl | rfl <;> assumption
    have := card_le_card hsub
    rw [Finset.card_pair hxy] at this
    rw [cnt] at hU
    omega
  by_cases hSe : ∃ j : Fin n, S j = c
  · set jS := Classical.choose hSe with hjSdef
    have hjS : S jS = c := Classical.choose_spec hSe
    have hjSi : jS ≠ i := by rintro rfl; exact hcb (hjS.symm.trans hSi)
    have hTe : ∃ j : Fin n, T j = c := by
      by_contra hTne
      have : jS = i := by simpa [f, hSe, hTne, hjSdef] using hEq
      exact hjSi this
    set jT := Classical.choose hTe with hjTdef
    have hjT : T jT = c := Classical.choose_spec hTe
    have hjEq : jS = jT := by simpa [f, hSe, hTe, hjSdef, hjTdef] using hEq
    funext k
    by_cases hki : k = i
    · subst hki; rw [hSi, hTi]
    · by_cases hkS : k = jS
      · subst hkS; rw [hjS, hjEq, hjT]
      · have hSk : S k ≠ c := fun h => hkS (uniq S hSc k jS h hjS)
        have hTk : T k ≠ c := fun h => hkS ((uniq T hTc k jT h hjT).trans hjEq.symm)
        rcases hSrest k hki with eS | eS
        · rcases hTrest k hki with eT | eT
          · rw [eS, eT]
          · exact absurd eT hTk
        · exact absurd eS hSk
  · have hTe : ¬ ∃ j : Fin n, T j = c := by
      intro hTe
      set jT := Classical.choose hTe with hjTdef
      have hjT : T jT = c := Classical.choose_spec hTe
      have hjTi : jT ≠ i := by rintro rfl; exact hcb (hjT.symm.trans hTi)
      have : i = jT := by simpa [f, hSe, hTe, hjTdef] using hEq
      exact hjTi this.symm
    funext k
    by_cases hki : k = i
    · subst hki; rw [hSi, hTi]
    · rcases hSrest k hki with eS | eS
      · rcases hTrest k hki with eT | eT
        · rw [eS, eT]
        · exact absurd ⟨k, eT⟩ hTe
      · exact absurd ⟨k, eS⟩ hSe

/-- On `singleMinority c b i` with `2 ≤ cnt c S`, the letter `c` is uniquely determined as the
only letter with count `≥ 2`, `b` as the unique non-identity letter with count `1`, and `i` as the
unique position with letter `b`; moreover `pqw S ≠ 0`. -/
private theorem singleMinority_ge_two_props {c b : Fin 4} (hc : c ≠ 0) (hb : b ≠ 0)
    (hcb : c ≠ b) {i : Fin n} {S : Fin n → Fin 4} (hS : S ∈ singleMinority c b i)
    (h2 : 2 ≤ cnt c S) :
    pqw S ≠ 0 ∧ cnt b S = 1 ∧
      (∀ a : Fin 4, a ≠ 0 → a ≠ c → a ≠ b → cnt a S = 0) := by
  obtain ⟨hSi, hrest⟩ := mem_singleMinority.1 hS
  have hcb_cnt : cnt b S = 1 := by
    rw [cnt]
    have hfilt : (univ.filter fun j : Fin n => S j = b) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hj
        by_contra hji
        rcases hrest j hji with h0 | h1
        · exact hb (hj.symm.trans h0)
        · exact hcb (h1.symm.trans hj)
      · rintro rfl; exact hSi
    rw [hfilt, card_singleton]
  have hother : ∀ a : Fin 4, a ≠ 0 → a ≠ c → a ≠ b → cnt a S = 0 := by
    intro a ha0 hac hab
    rw [cnt, card_eq_zero, filter_eq_empty_iff]
    intro j _ hja
    by_cases hji : j = i
    · subst hji; exact hab (hja.symm.trans hSi)
    · rcases hrest j hji with h0 | h1
      · exact ha0 (hja.symm.trans h0)
      · exact hac (hja.symm.trans h1)
  have hdev : 0 < dev c S := card_pos.2 ⟨i, by simp [hSi, hb, hcb.symm]⟩
  have hpqw : 0 < pqw S := by
    have := cnt_mul_dev_le_pqw hc S
    have : 0 < cnt c S * dev c S := Nat.mul_pos (by omega) hdev
    omega
  exact ⟨hpqw.ne', hcb_cnt, hother⟩

/-- **Exact Jensen lower bound for sparse random IQP circuits** (arXiv:2404.19005, Theorem
`lem:ac`, matching the exact threshold constant `1`): for every `n ≥ 2` and every `ℓ : ℕ`,
`3 - (6 n² + 2) / 2^n + 3 n (1 - 1 / n)^ℓ ≤ 2^n E ∑_x p(x)²`. -/
theorem sharp_lower_bound_pow (hn : 2 ≤ n) (ℓ : ℕ) :
    3 - (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n + 3 * n * (1 - 1 / (n : ℝ)) ^ ℓ ≤
      2 ^ n * avgCollisionSparse n ℓ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC : (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hCpos : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  set f : (Fin n → Fin 4) → ℝ := fun S => (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ with hf
  have hpqwle : ∀ S : Fin n → Fin 4, (pqw S : ℝ) ≤ n.choose 2 := fun S => by
    rw [← card_pair, pqw, ← Finset.card_univ]
    exact_mod_cast card_filter_le _ _
  have hf0 : ∀ S, 0 ≤ f S := fun S => pow_nonneg (by
    rw [sub_nonneg, div_le_one hCpos]; exact hpqwle S) ℓ
  have hf1 : ∀ S, f S ≤ 1 := fun S => pow_le_one₀ (by
    rw [sub_nonneg, div_le_one hCpos]; exact hpqwle S) (by
    have : 0 ≤ (pqw S : ℝ) / n.choose 2 := by positivity
    linarith)
  -- Jensen lower bound on each single-minority family `singleMinority c b i`
  have hjensen : ∀ (p : Fin 4 × Fin 4), p ∈ nonZeroDistinctPairs → ∀ i : Fin n,
      (2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ - n ≤
        ∑ S ∈ (singleMinority p.1 p.2 i).filter (fun S => 2 ≤ cnt p.1 S), f S := by
    intro p hp i
    simp only [nonZeroDistinctPairs, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hc0, hb0, hcb⟩ := hp
    set F := singleMinority p.1 p.2 i with hFdef
    have hcardF : (#F : ℝ) = 2 ^ (n - 1) := by exact_mod_cast card_singleMinority hc0 p.2 i
    have h2pos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    have hw0 : ∀ S ∈ F, (0 : ℝ) ≤ ((2 : ℝ) ^ (n - 1))⁻¹ :=
      fun _ _ => inv_nonneg.2 h2pos.le
    have hw1 : ∑ _S ∈ F, ((2 : ℝ) ^ (n - 1))⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, hcardF, mul_inv_cancel₀ h2pos.ne']
    have hmem : ∀ S ∈ F, 1 - (cnt p.1 S : ℝ) / n.choose 2 ∈ Set.Ici (0 : ℝ) := by
      intro S hS
      rw [Set.mem_Ici, sub_nonneg, div_le_one hCpos]
      have hle_n1 : cnt p.1 S ≤ n - 1 := by
        obtain ⟨hSi, _⟩ := mem_singleMinority.1 hS
        have hsub : (univ.filter fun j : Fin n => S j = p.1) ⊆ univ.erase i := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          refine mem_erase.2 ⟨?_, mem_univ _⟩
          rintro rfl
          exact hcb (hj.symm.trans hSi)
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
        exact this
      have hle_C : n - 1 ≤ n.choose 2 := by
        rw [Nat.choose_two_right]
        have : 2 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hn
        omega
      exact_mod_cast hle_n1.trans hle_C
    have hj := (convexOn_pow ℓ).map_sum_le hw0 hw1 hmem
    have havg : ∑ S ∈ F, ((2 : ℝ) ^ (n - 1))⁻¹ • (1 - (cnt p.1 S : ℝ) / n.choose 2) =
        1 - 1 / (n : ℝ) := by
      have hsumR : 2 * ∑ S ∈ F, (cnt p.1 S : ℝ) = ((n - 1 : ℕ) : ℝ) * 2 ^ (n - 1) := by
        exact_mod_cast two_mul_sum_cnt_singleMinority hc0 hcb i
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsumR
      simp only [smul_eq_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
        hcardF, ← sum_div]
      rw [hC]
      field_simp [h2pos.ne', hn0.ne', hn1.ne']
      linarith
    have hsum_ge : (2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ ≤ ∑ S ∈ F, f S := by
      rw [havg] at hj
      have hmul := mul_le_mul_of_nonneg_left hj h2pos.le
      simp only [smul_eq_mul, ← mul_sum] at hmul
      rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul] at hmul
      refine hmul.trans (sum_le_sum fun S hS => ?_)
      refine pow_le_pow_left₀ (by simpa [Set.mem_Ici] using hmem S hS) ?_ ℓ
      have hpqw : (pqw S : ℝ) ≤ cnt p.1 S := by
        exact_mod_cast pqw_le_cnt_of_mem_singleMinority hS
      have : (pqw S : ℝ) / n.choose 2 ≤ (cnt p.1 S : ℝ) / n.choose 2 :=
        div_le_div_of_nonneg_right hpqw hCpos.le
      linarith
    have hsplit := sum_filter_add_sum_filter_not F (fun S => 2 ≤ cnt p.1 S) f
    have hsmall : ∑ S ∈ F.filter (fun S => ¬ 2 ≤ cnt p.1 S), f S ≤ n := by
      calc ∑ S ∈ F.filter (fun S => ¬ 2 ≤ cnt p.1 S), f S
          ≤ ∑ _S ∈ F.filter (fun S => ¬ 2 ≤ cnt p.1 S), (1 : ℝ) :=
            sum_le_sum fun S _ => hf1 S
        _ ≤ n := by
            rw [sum_const, nsmul_eq_mul, mul_one]
            have hlt : F.filter (fun S => ¬ 2 ≤ cnt p.1 S) =
                F.filter (fun S => cnt p.1 S < 2) := by
              congr 1; ext S; simp
            rw [hlt]
            exact_mod_cast card_filter_cnt_lt_two_le hcb i
    linarith
  -- Disjointness across all `6n` triples `(p, i)` and disjointness from `B = {pqw = 0}`
  let idx := nonZeroDistinctPairs ×ˢ (univ : Finset (Fin n))
  let G : (Fin 4 × Fin 4) × Fin n → Finset (Fin n → Fin 4) := fun q =>
    (singleMinority q.1.1 q.1.2 q.2).filter (fun S => 2 ≤ cnt q.1.1 S)
  have hdisj : (idx : Set ((Fin 4 × Fin 4) × Fin n)).PairwiseDisjoint G := by
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [idx, mem_coe, mem_product, mem_univ, and_true, nonZeroDistinctPairs, mem_filter,
      true_and] at hq₁ hq₂
    refine disjoint_left.2 fun S hS₁ hS₂ => hne ?_
    obtain ⟨hS₁m, hS₁2⟩ := mem_filter.1 hS₁
    obtain ⟨hS₂m, hS₂2⟩ := mem_filter.1 hS₂
    obtain ⟨_, h1b, h1o⟩ :=
      singleMinority_ge_two_props hq₁.1 hq₁.2.1 hq₁.2.2 hS₁m hS₁2
    obtain ⟨_, h2b, h2o⟩ :=
      singleMinority_ge_two_props hq₂.1 hq₂.2.1 hq₂.2.2 hS₂m hS₂2
    have hc_eq : q₁.1.1 = q₂.1.1 := by
      by_contra hne_c
      by_cases hcb : q₁.1.1 = q₂.1.2
      · rw [hcb] at hS₁2; omega
      · have := h2o q₁.1.1 hq₁.1 hne_c hcb; omega
    have hb_eq : q₁.1.2 = q₂.1.2 := by
      by_contra hne_b
      by_cases hbc : q₁.1.2 = q₂.1.1
      · rw [hbc] at h1b; omega
      · have := h2o q₁.1.2 hq₁.2.1 hbc hne_b; omega
    have hi_eq : q₁.2 = q₂.2 := by
      have h1i := (mem_singleMinority.1 hS₁m).1
      have h2r := (mem_singleMinority.1 hS₂m).2
      by_contra hne_i
      rcases h2r q₁.2 hne_i with h0 | h1
      · exact hq₁.2.1 (h1i.symm.trans h0)
      · exact hq₂.2.2 (h1.symm.trans (h1i.trans hb_eq))
    exact Prod.ext (Prod.ext hc_eq hb_eq) hi_eq
  set B := (univ : Finset (Fin n → Fin 4)).filter (fun S => pqw S = 0) with hBdef
  set A := idx.biUnion G with hAdef
  have hAB : Disjoint B A := by
    refine disjoint_left.2 fun S hB hA => ?_
    obtain ⟨q, hq, hSq⟩ := mem_biUnion.1 hA
    simp only [idx, mem_product, mem_univ, and_true, nonZeroDistinctPairs, mem_filter,
      true_and] at hq
    obtain ⟨hSm, hS2⟩ := mem_filter.1 hSq
    exact (singleMinority_ge_two_props hq.1 hq.2.1 hq.2.2 hSm hS2).1 (mem_filter.1 hB).2
  have hBsum : ∑ S ∈ B, f S = 3 * 2 ^ n - 2 := by
    have h1 : ∀ S ∈ B, f S = 1 := fun S hS => by
      rw [hf]; simp only; rw [(mem_filter.1 hS).2]; simp
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, hBdef, card_pqw_eq_zero]
    have h2 : 2 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    rw [Nat.cast_sub h2]; norm_num
  have hAsum :
      6 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ - n) ≤
        ∑ S ∈ A, f S := by
    rw [hAdef, sum_biUnion hdisj]
    have hcard_idx : (#idx : ℝ) = 6 * n := by
      simp only [idx, card_product, card_nonZeroDistinctPairs, card_univ, Fintype.card_fin]
      push_cast; ring
    calc 6 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ - n)
        = ∑ _q ∈ idx, ((2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ - n) := by
          rw [sum_const, nsmul_eq_mul, hcard_idx]
      _ ≤ ∑ q ∈ idx, ∑ S ∈ G q, f S :=
          sum_le_sum fun q hq => hjensen q.1 (mem_product.1 hq).1 q.2
  have htot :
      (3 * 2 ^ n - 2) + 6 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ - n) ≤
        ∑ S, f S := by
    rw [← hBsum]
    calc ∑ S ∈ B, f S + 6 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ - n)
        ≤ ∑ S ∈ B, f S + ∑ S ∈ A, f S := by linarith
      _ = ∑ S ∈ B ∪ A, f S := (sum_union hAB).symm
      _ ≤ ∑ S, f S := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hf0 S
  rw [avgCollisionSparse_eq ℓ hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have h2n : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.2 h2pos.le)
  have heq : ((2 : ℝ) ^ n)⁻¹ * ((3 * 2 ^ n - 2) +
      6 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * (1 - 1 / (n : ℝ)) ^ ℓ - n)) =
      3 - (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n + 3 * n * (1 - 1 / (n : ℝ)) ^ ℓ := by
    rw [h2n]
    have h2m1 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    field_simp
    ring
  linarith

/-- **Exponential form of the sharp lower bound**: for every `n ≥ 2` and every `ℓ : ℕ`,
`3 - (6 n² + 2) / 2^n + 3 n exp (-ℓ / (n - 1)) ≤ 2^n E ∑_x p(x)²`. -/
theorem sharp_lower_bound_exp (hn : 2 ≤ n) (ℓ : ℕ) :
    3 - (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n + 3 * n * Real.exp (-(ℓ / ((n : ℝ) - 1))) ≤
      2 ^ n * avgCollisionSparse n ℓ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbase : Real.exp (-(1 / ((n : ℝ) - 1))) ≤ 1 - 1 / (n : ℝ) := by
    rw [Real.exp_neg]
    have h1 : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
    have h2 : (1 + 1 / ((n : ℝ) - 1))⁻¹ = 1 - 1 / (n : ℝ) := by
      field_simp [hn0.ne', hn1.ne']
      ring
    rw [← h2]
    exact inv_anti₀ (by positivity) h1
  have hpow : Real.exp (-(ℓ / ((n : ℝ) - 1))) ≤ (1 - 1 / (n : ℝ)) ^ ℓ := by
    calc Real.exp (-(ℓ / ((n : ℝ) - 1)))
        = Real.exp (-(1 / ((n : ℝ) - 1))) ^ ℓ := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ (1 - 1 / (n : ℝ)) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos _).le hbase ℓ
  have hlow := sharp_lower_bound_pow hn ℓ
  have h3n : 0 ≤ 3 * (n : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow h3n]

/-- **Sharp necessity of depth `n log n`** (arXiv:2404.19005, Theorem `lem:ac`, doubling the
previous `(n/2) log n` constant of `FT/IQPSparseDivergence.lean` to the exact constant `1`):
for every `n ≥ 2` and `ε > 0`, if `2^n E ∑_x p(x)² ≤ 3 + ε` then
`ℓ ≥ (n - 1) log (3 n / (ε + (6 n² + 2) / 2^n))`. -/
theorem sharp_le_depth_of_two_pow_mul_avgCollisionSparse_le (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (h : 2 ^ n * avgCollisionSparse n ℓ ≤ 3 + ε) :
    ((n : ℝ) - 1) * Real.log (3 * n / (ε + (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n)) ≤ ℓ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlow := sharp_lower_bound_exp hn ℓ
  set δ := ε + (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n with hδ
  have hδ0 : 0 < δ := by positivity
  have he : Real.exp (-(ℓ / ((n : ℝ) - 1))) ≤ δ / (3 * n) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog : -(ℓ / ((n : ℝ) - 1)) ≤ Real.log (δ / (3 * n)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; exact he
  have hinv : Real.log (3 * n / δ) = -Real.log (δ / (3 * n)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  have hmul : ((n : ℝ) - 1) * ((ℓ : ℝ) / ((n : ℝ) - 1)) = ℓ := by field_simp [hn1.ne']
  nlinarith

/-- **Divergence below the threshold `ℓ = n log n`**: for every `η > 0` and every depth sequence
with `ℓ(n) ≤ (1 - η) n log n` eventually, `2^n E ∑_x p(x)² → +∞`. -/
theorem tendsto_two_pow_mul_avgCollisionSparse_atTop_of_lt_one {η : ℝ} (hη : 0 < η)
    {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ (n : ℕ) in atTop, (ℓ n : ℝ) ≤ (1 - η) * n * Real.log n) :
    Tendsto (fun n => 2 ^ n * avgCollisionSparse n (ℓ n)) atTop atTop := by
  have hpoly : Tendsto (fun n : ℕ => (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hlim : Tendsto (fun n : ℕ => 6 * ((n : ℝ) ^ 2 / 2 ^ n) + 2 * (1 / 2 : ℝ) ^ n) atTop
        (𝓝 0) := by
      simpa using (hpow.const_mul 6).add (h0.const_mul 2)
    refine hlim.congr fun n => ?_
    rw [one_div, inv_pow]; ring
  have hpow_atTop : Tendsto (fun n : ℕ => 3 * Real.exp (η / 2 * Real.log n)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by positivity)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  have h_lb : Tendsto (fun n : ℕ =>
      3 - (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n + 3 * Real.exp (η / 2 * Real.log n)) atTop atTop := by
    have h3 : Tendsto (fun n : ℕ => 3 - (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.sub hpoly
    exact h3.add_atTop hpow_atTop
  refine tendsto_atTop_mono' atTop ?_ h_lb
  -- Eventually `n ≥ 2` and `(1 - η) n / (n - 1) ≤ 1 - η / 2`
  have hratio : ∀ᶠ n : ℕ in atTop, (1 - η) * (n : ℝ) / ((n : ℝ) - 1) ≤ 1 - η / 2 := by
    have hge : ∀ᶠ n : ℕ in atTop, (2 / η + 1 : ℝ) ≤ n :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / η + 1))
    filter_upwards [hge, eventually_ge_atTop 2] with n hn hn2
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    rw [div_le_iff₀ hn1]
    have hηn : 2 ≤ η * ((n : ℝ) - 1) := by
      have : 2 / η ≤ (n : ℝ) - 1 := by linarith
      have := mul_le_mul_of_nonneg_left this hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at this
    nlinarith
  filter_upwards [hℓ, hratio, eventually_ge_atTop 2] with n hℓn hr hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlow := sharp_lower_bound_exp hn2 (ℓ n)
  have hexp_le : (ℓ n : ℝ) / ((n : ℝ) - 1) ≤ (1 - η / 2) * Real.log n := by
    calc (ℓ n : ℝ) / ((n : ℝ) - 1)
        ≤ ((1 - η) * n * Real.log n) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right hℓn hn1.le
      _ = ((1 - η) * n / ((n : ℝ) - 1)) * Real.log n := by ring
      _ ≤ (1 - η / 2) * Real.log n := mul_le_mul_of_nonneg_right hr hlog
  have hterm :
      Real.exp (η / 2 * Real.log n) ≤ n * Real.exp (-((ℓ n : ℝ) / ((n : ℝ) - 1))) := by
    calc Real.exp (η / 2 * Real.log n)
        = Real.exp (Real.log n + -((1 - η / 2) * Real.log n)) := by congr 1; ring
      _ = n * Real.exp (-((1 - η / 2) * Real.log n)) := by
          rw [Real.exp_add, Real.exp_log hn0]
      _ ≤ n * Real.exp (-((ℓ n : ℝ) / ((n : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hn0.le
  nlinarith

/-- **Failure of anticoncentration right at the critical threshold `ℓ = n log n`**: for all
sufficiently large `n` and `ℓ ≤ n log n`, `2^n E ∑_x p(x)² ≥ 5` (i.e. `χ̄ ≥ 4`). -/
theorem eventually_five_le_at_critical_depth :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, (ℓ : ℝ) ≤ n * Real.log n →
      (5 : ℝ) ≤ 2 ^ n * avgCollisionSparse n ℓ := by
  have hpoly : Tendsto (fun n : ℕ => (6 * (n : ℝ) ^ 2 + 2) / 2 ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hlim : Tendsto (fun n : ℕ => 6 * ((n : ℝ) ^ 2 / 2 ^ n) + 2 * (1 / 2 : ℝ) ^ n) atTop
        (𝓝 0) := by
      simpa using (hpow.const_mul 6).add (h0.const_mul 2)
    refine hlim.congr fun n => ?_
    rw [one_div, inv_pow]; ring
  have hlogdiv : Tendsto (fun n : ℕ => Real.log n / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' ?_ ?_ hsq
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg n)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
        have hlog_sq : Real.log n = 2 * Real.log (Real.sqrt n) := by
          rw [Real.log_sqrt hn0.le]; ring
        have hle : Real.log (Real.sqrt n) ≤ Real.sqrt n := by
          linarith [Real.log_le_sub_one_of_pos hsq0]
        rw [div_le_div_iff₀ hn0 hsq0]
        have hmul : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
        nlinarith [mul_le_mul_of_nonneg_right hle hsq0.le]
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop (R := ℝ)))
      have := hinv.inv₀ one_ne_zero
      simp only [inv_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      field_simp [hn0.ne', hn1.ne']
    have hmul : Tendsto (fun n : ℕ => (Real.log n / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)))
        atTop (𝓝 0) := by simpa using h2.mul h3
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn0]
  have h1 := hpoly.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have h2 := hlogdiv.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [h1, h2, eventually_ge_atTop 2] with n hp hl hn2 ℓ hℓ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hlow := sharp_lower_bound_exp hn2 ℓ
  have hexp_le : (ℓ : ℝ) / ((n : ℝ) - 1) ≤ Real.log n + Real.log n / ((n : ℝ) - 1) := by
    calc (ℓ : ℝ) / ((n : ℝ) - 1)
        ≤ (n * Real.log n) / ((n : ℝ) - 1) := div_le_div_of_nonneg_right hℓ hn1.le
      _ = Real.log n + Real.log n / ((n : ℝ) - 1) := by field_simp [hn1.ne']; ring
  have hexp_ge : 3 / 4 ≤ n * Real.exp (-((ℓ : ℝ) / ((n : ℝ) - 1))) := by
    have he1 : Real.exp (-(Real.log n + Real.log n / ((n : ℝ) - 1))) ≤
        Real.exp (-((ℓ : ℝ) / ((n : ℝ) - 1))) := Real.exp_le_exp.2 (by linarith)
    have he2 : n * Real.exp (-(Real.log n + Real.log n / ((n : ℝ) - 1))) =
        Real.exp (-(Real.log n / ((n : ℝ) - 1))) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hn0, ← mul_assoc,
        mul_inv_cancel₀ hn0.ne', one_mul]
    have he3 : 3 / 4 ≤ Real.exp (-(Real.log n / ((n : ℝ) - 1))) := by
      calc (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
        _ ≤ 1 - Real.log n / ((n : ℝ) - 1) := by linarith
        _ ≤ Real.exp (-(Real.log n / ((n : ℝ) - 1))) := Real.one_sub_le_exp_neg _
    nlinarith [mul_le_mul_of_nonneg_left he1 hn0.le]
  linarith

/-- **Exact sharp anticoncentration phase transition at `ℓ_c = n log n`** (arXiv:2404.19005,
Theorem `lem:ac`, sharp threshold):
1. Above `n log n`: for `η > 0`, `ℓ(n) ≥ (1 + η) n log n`, `2^n E ∑_x p(x)² → 3` (`χ̄ → 2`).
2. Below `n log n`: for `η > 0`, `ℓ(n) ≤ (1 - η) n log n`, `2^n E ∑_x p(x)² → +∞`. -/
theorem sharp_anticoncentration_phase_transition :
    (∀ {η : ℝ}, 0 < η → ∀ {ℓ : ℕ → ℕ},
        (∀ᶠ (n : ℕ) in atTop, (1 + η) * n * Real.log n ≤ ℓ n) →
        Tendsto (fun n => 2 ^ n * avgCollisionSparse n (ℓ n)) atTop (𝓝 3)) ∧
    (∀ {η : ℝ}, 0 < η → ∀ {ℓ : ℕ → ℕ},
        (∀ᶠ (n : ℕ) in atTop, (ℓ n : ℝ) ≤ (1 - η) * n * Real.log n) →
        Tendsto (fun n => 2 ^ n * avgCollisionSparse n (ℓ n)) atTop atTop) :=
  ⟨fun {_} hη {_} hℓ => tendsto_two_pow_mul_avgCollisionSparse_of_gt_one hη hℓ,
   fun {_} hη {_} hℓ => tendsto_two_pow_mul_avgCollisionSparse_atTop_of_lt_one hη hℓ⟩

end Sparse

end IQP
