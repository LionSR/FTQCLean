/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fujiwara's bound on polynomial roots

Let `P(z) = ∑_{j ≤ n} aⱼ zʲ` with `aₙ ≠ 0`, and let `M ≥ 0` satisfy
`|a_{n-k}| ≤ |aₙ| Mᵏ` for `1 ≤ k ≤ n` (the least such `M` is `max_k |a_{n-k}/aₙ|^{1/k}`).

* `fujiwara` : every root of `P` satisfies `|z| ≤ 2 M`.

The proof compares `|aₙ zⁿ|` with `∑ₖ |aₙ| Mᵏ |z|^{n-k} = |aₙ| |z|ⁿ ∑ₖ (M/|z|)ᵏ`, which is
`< |aₙ| |z|ⁿ` as soon as `M / |z| < 1/2`.
-/

open Finset

namespace Fujiwara

/-- `∑_{k=1}^{n} tᵏ < 1` for `0 ≤ t ≤ 1/2`. -/
theorem sum_pow_lt_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, t ^ (k + 1) < 1 := by
  have hgeom : ∑ k ∈ range n, t ^ (k + 1) ≤ ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) :=
    sum_le_sum fun k _ => pow_le_pow_left₀ h0 h1 _
  have : ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ n := by
    clear hgeom
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- **Fujiwara's bound.** -/
theorem fujiwara {a : ℕ → ℂ} {n : ℕ} (han : a n ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hcoef : ∀ k ∈ Icc 1 n, ‖a (n - k)‖ ≤ ‖a n‖ * M ^ k) {z : ℂ}
    (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) : ‖z‖ ≤ 2 * M := by
  by_contra hlt
  push Not at hlt
  set r := ‖z‖
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hlt
  have hA : 0 < ‖a n‖ := norm_pos_iff.2 han
  -- `aₙ zⁿ = -∑_{k=1}^{n} a_{n-k} z^{n-k}`
  have hsplit : ∑ j ∈ range (n + 1), a j * z ^ j =
      a n * z ^ n + ∑ k ∈ range n, a (n - (k + 1)) * z ^ (n - (k + 1)) := by
    rw [sum_range_succ, add_comm, ← sum_range_reflect]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [show n - 1 - k = n - (k + 1) by omega]
  rw [hsplit] at hz
  have heq : a n * z ^ n = -∑ k ∈ range n, a (n - (k + 1)) * z ^ (n - (k + 1)) := by
    linear_combination hz
  have hnorm := congrArg norm heq
  rw [norm_neg, norm_mul, norm_pow] at hnorm
  have hb : ‖∑ k ∈ range n, a (n - (k + 1)) * z ^ (n - (k + 1))‖ ≤
      ‖a n‖ * r ^ n * ∑ k ∈ range n, (M / r) ^ (k + 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [norm_mul, norm_pow]
    have hc := hcoef (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hpow : r ^ n = r ^ (n - (k + 1)) * r ^ (k + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, div_pow]
    have hrk : 0 < r ^ (k + 1) := pow_pos hr _
    calc ‖a (n - (k + 1))‖ * r ^ (n - (k + 1)) ≤ ‖a n‖ * M ^ (k + 1) * r ^ (n - (k + 1)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ‖a n‖ * (r ^ (n - (k + 1)) * r ^ (k + 1)) * (M ^ (k + 1) / r ^ (k + 1)) := by
          field_simp
  have ht : M / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]; linarith
  have hlt1 := sum_pow_lt_one (div_nonneg hM hr.le) ht n
  have hpos : 0 < ‖a n‖ * r ^ n := by positivity
  have : ‖a n‖ * r ^ n < ‖a n‖ * r ^ n := by
    calc ‖a n‖ * r ^ n = ‖∑ k ∈ range n, a (n - (k + 1)) * z ^ (n - (k + 1))‖ := hnorm
      _ ≤ ‖a n‖ * r ^ n * ∑ k ∈ range n, (M / r) ^ (k + 1) := hb
      _ < ‖a n‖ * r ^ n * 1 := mul_lt_mul_of_pos_left hlt1 hpos
      _ = ‖a n‖ * r ^ n := mul_one _
  exact lt_irrefl _ this

end Fujiwara
