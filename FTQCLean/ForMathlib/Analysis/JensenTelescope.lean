/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Real inequalities: Sedrakyan with zeros, Jensen for uniform weights, telescoping

Elementary real inequalities, used by the dephasing storage bounds
(`FTQCLean.FT.Assumptions.DephasingStorageClifford`, `FTQCLean.FT.Assumptions.DephasingStorage`
and `FTQCLean.FT.Assumptions.DephasingStorageGeneral`) and not specific to them.

## Main statements

* `Finset.sq_sum_div_le_sum_sq_div_of_abs_le`: Sedrakyan's lemma `(∑ eᵢ)² / ∑ sᵢ ≤ ∑ eᵢ² / sᵢ`
  for `|eᵢ| ≤ sᵢ`, which allows `sᵢ = 0` (Mathlib's `Finset.sq_sum_div_le_sum_sq_div` needs
  `sᵢ > 0`), and its two-term weighted form `sq_add_div_le`.
* `Real.negMulLog_sum_le`: subadditivity of `x ↦ -x log x` on `[0, ∞)`.
* `ConvexOn.nat_mul_le_sum`: Jensen for uniform weights and a convex nonincreasing function,
  `T f(B / T) ≤ ∑_{t < T} f(e t)` when `∑ e t ≤ B`; `Real.nat_mul_exp_neg_le_sum`, its case
  `f x = exp (-a x)`.
* `Real.mul_log_le_of_sum_exp_le`: if `∑_{t < T} K exp (-r e t) ≤ δ` and `∑ e t ≤ B`, then
  `T log (K T / δ) ≤ r B`.
* `Real.le_exp_neg_sum_of_le_mul_one_sub`: telescoping a per-step contraction,
  `β T ≤ exp (-∑ x k)` when `β (k + 1) ≤ β k (1 - x k)`.
* `Real.half_le_one_sub_exp_neg`: `S / 2 ≤ 1 - exp (-S)` for `0 ≤ S ≤ 1`.
-/

open Finset Real

namespace Finset

/-- **Sedrakyan's lemma with zero denominators**: `(∑ eᵢ)² / ∑ sᵢ ≤ ∑ eᵢ² / sᵢ` for `|eᵢ| ≤ sᵢ`,
with Lean's convention `x / 0 = 0`. The terms with `sᵢ = 0` have `eᵢ = 0`, and the others are
`Finset.sq_sum_div_le_sum_sq_div`. -/
theorem sq_sum_div_le_sum_sq_div_of_abs_le {ι : Type*} (u : Finset ι) (e s : ι → ℝ)
    (hes : ∀ i ∈ u, |e i| ≤ s i) :
    (∑ i ∈ u, e i) ^ 2 / (∑ i ∈ u, s i) ≤ ∑ i ∈ u, e i ^ 2 / s i := by
  classical
  have hzero : ∀ i ∈ u, ¬ 0 < s i → s i = 0 ∧ e i = 0 := fun i hi h => by
    have h0 := (abs_nonneg (e i)).trans (hes i hi)
    have hs : s i = 0 := le_antisymm (not_lt.mp h) h0
    exact ⟨hs, abs_eq_zero.mp (le_antisymm (hs ▸ hes i hi) (abs_nonneg _))⟩
  have hfilt : ∀ f : ι → ℝ, (∀ i ∈ u, ¬ 0 < s i → f i = 0) →
      ∑ i ∈ u, f i = ∑ i ∈ u.filter (fun i => 0 < s i), f i := fun f hf => by
    rw [sum_filter]
    exact sum_congr rfl fun i hi => by split_ifs with h <;> simp [hf i hi, h]
  rw [hfilt e fun i hi h => (hzero i hi h).2, hfilt s fun i hi h => (hzero i hi h).1,
    hfilt (fun i => e i ^ 2 / s i) fun i hi h => by simp [(hzero i hi h).2]]
  exact sq_sum_div_le_sum_sq_div _ e fun i hi => (mem_filter.mp hi).2

end Finset

/-- **Two-term Sedrakyan's lemma, weighted** (joint convexity of the perspective of `x ↦ x²`):
`(w a + v b)² / (w A + v B) ≤ w (a² / A) + v (b² / B)` for `w, v ≥ 0`, `|a| ≤ A`, `|b| ≤ B`, with
Lean's convention `x / 0 = 0`. -/
theorem sq_add_div_le {w v a b A B : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hA : |a| ≤ A) (hB : |b| ≤ B) :
    (w * a + v * b) ^ 2 / (w * A + v * B) ≤ w * (a ^ 2 / A) + v * (b ^ 2 / B) := by
  have key : ∀ {x y X : ℝ}, 0 ≤ x → (x * y) ^ 2 / (x * X) = x * (y ^ 2 / X) := fun {x y X} hx => by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [mul_pow, sq x, mul_div_mul_comm, mul_div_cancel_right₀ _ hx.ne']
  have h := sq_sum_div_le_sum_sq_div_of_abs_le (Finset.univ : Finset (Fin 2)) ![w * a, v * b]
    ![w * A, v * B] fun i _ => by
      fin_cases i <;> simp [abs_mul, abs_of_nonneg, hw, hv, mul_le_mul_of_nonneg_left, hA, hB]
  simpa [Fin.sum_univ_two, key hw, key hv] using h

namespace Real

/-- **Subadditivity of `x ↦ -x log x`** on nonnegative reals:
`η(∑ fᵢ) ≤ ∑ η(fᵢ)` for `fᵢ ≥ 0`. -/
theorem negMulLog_sum_le {ι : Type*} (t : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ t, 0 ≤ f i) :
    negMulLog (∑ i ∈ t, f i) ≤ ∑ i ∈ t, negMulLog (f i) := by
  rw [negMulLog, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [negMulLog, neg_mul, neg_le_neg_iff]
  rcases (hf i hi).eq_or_lt with h | h
  · rw [← h]; simp
  · exact mul_le_mul_of_nonneg_left (log_le_log h (Finset.single_le_sum hf hi)) (hf i hi)

end Real

/-- **Jensen's inequality for uniform weights and a convex nonincreasing function.** If `f` is
convex and nonincreasing and `∑_{t < T} e t ≤ B` with `T > 0`, then
`T f(B / T) ≤ ∑_{t < T} f(e t)`. -/
theorem ConvexOn.nat_mul_le_sum {T : ℕ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hanti : Antitone f) {e : ℕ → ℝ} {B : ℝ} (hse : ∑ t ∈ range T, e t ≤ B) :
    (T : ℝ) * f (B / T) ≤ ∑ t ∈ range T, f (e t) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hw : ∑ _t ∈ range T, (1 / (T : ℝ)) = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have hJ := hf.map_sum_le (t := range T) (w := fun _ => 1 / (T : ℝ)) (p := e)
    (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hmono : f (B / T) ≤ f (1 / T * ∑ t ∈ range T, e t) :=
    hanti (by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hse hTpos.le)
  calc (T : ℝ) * f (B / T) ≤ T * (1 / T * ∑ t ∈ range T, f (e t)) := by gcongr; exact hmono.trans hJ
    _ = ∑ t ∈ range T, f (e t) := by field_simp

namespace Real

/-- **Jensen's inequality for the exponential**: `T exp (-a E / T) ≤ ∑_{k < T} exp (-a e k)` when
`∑_{k < T} e k ≤ E` and `a ≥ 0`. -/
theorem nat_mul_exp_neg_le_sum {T : ℕ} (hT : 0 < T) {e : ℕ → ℝ} {a E : ℝ} (ha : 0 ≤ a)
    (hE : ∑ k ∈ range T, e k ≤ E) :
    (T : ℝ) * exp (-(a * E / T)) ≤ ∑ k ∈ range T, exp (-(a * e k)) := by
  have hconv : ConvexOn ℝ Set.univ fun x : ℝ => exp (-(a * x)) := by
    have := convexOn_exp.comp_linearMap ((-a) • LinearMap.id (R := ℝ) (M := ℝ))
    simpa [Function.comp_def] using this
  have hanti : Antitone fun x : ℝ => exp (-(a * x)) := fun x y hxy =>
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy ha))
  simpa [mul_div_assoc] using hconv.nat_mul_le_sum hT hanti hE

/-- **The final optimization of an exponential tradeoff.** If `K > 0`, `r ≥ 0`, `δ > 0`, the
terms `K exp (-r e t)` for `t < T` sum to at most `δ` and the `e t` sum to at most `B`, then
`T log (K T / δ) ≤ r B`. -/
theorem mul_log_le_of_sum_exp_le {T : ℕ} (hT : 0 < T) {K r δ B : ℝ} (hK : 0 < K) (hr : 0 ≤ r)
    (hδ : 0 < δ) {e : ℕ → ℝ} (hs : ∑ t ∈ range T, K * exp (-(r * e t)) ≤ δ)
    (hse : ∑ t ∈ range T, e t ≤ B) : (T : ℝ) * log (K * T / δ) ≤ r * B := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hJ := nat_mul_exp_neg_le_sum hT hr hse
  rw [← mul_sum] at hs
  have h1 : K * T / δ ≤ exp (r * B / T) := by
    rw [div_le_iff₀ hδ, ← div_le_iff₀' (exp_pos _), div_eq_mul_inv, ← exp_neg]
    nlinarith
  calc (T : ℝ) * log (K * T / δ) ≤ T * (r * B / T) := by
        gcongr
        rw [← log_exp (r * B / T)]
        exact log_le_log (by positivity) h1
    _ = r * B := by field_simp

/-- **Telescoping a per-step contraction**: if `β 0 ≤ 1`, `x k ≤ 1` and
`β (k + 1) ≤ β k (1 - x k)` for `k < T`, then `β T ≤ exp (-∑_{k < T} x k)`. -/
theorem le_exp_neg_sum_of_le_mul_one_sub {T : ℕ} {β x : ℕ → ℝ} (hβ0 : β 0 ≤ 1)
    (hx1 : ∀ k, x k ≤ 1) (hstep : ∀ k < T, β (k + 1) ≤ β k * (1 - x k)) :
    β T ≤ exp (-∑ k ∈ range T, x k) := by
  induction T with
  | zero => simpa using hβ0
  | succ T ih =>
    have ih' := ih fun k hk => hstep k (Nat.lt_succ_of_lt hk)
    rw [sum_range_succ, neg_add, exp_add]
    calc β (T + 1) ≤ β T * (1 - x T) := hstep T (Nat.lt_succ_self T)
      _ ≤ exp (-∑ k ∈ range T, x k) * exp (-x T) :=
        mul_le_mul ih' (by linarith [add_one_le_exp (-x T)]) (by linarith [hx1 T]) (exp_pos _).le

/-- `S / 2 ≤ 1 - exp (-S)` for `0 ≤ S ≤ 1`. -/
theorem half_le_one_sub_exp_neg {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) : S / 2 ≤ 1 - exp (-S) := by
  have hpos : 0 < 1 + S := by linarith
  have : exp (-S) ≤ 1 / (1 + S) := by
    rw [exp_neg, ← one_div, div_le_div_iff_of_pos_left one_pos (exp_pos S) hpos]
    linarith [add_one_le_exp S]
  have h2 : 1 / (1 + S) ≤ 1 - S / 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

end Real
