/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Optimal allocation in stratified sampling

A population is split into strata `h` with weights `W_h ≥ 0`, `∑ W_h = 1`, and within-stratum
standard deviations `S_h ≥ 0`. Allocating `n_h > 0` of a total budget `n = ∑ n_h` sample units
to stratum `h`, the stratified mean has variance (ignoring finite population corrections, which
do not depend on the allocation) `V(n) = ∑ W_h² S_h² / n_h`.

* `Neyman.var_ge` (**Neyman**): `V(n) ≥ (∑ W_h S_h)² / n` for every allocation.
* `Neyman.var_neyman`: the allocation `n_h = n W_h S_h / ∑ W_k S_k` attains the bound.
* `Neyman.var_prop`: proportional allocation `n_h = n W_h` has `V = ∑ W_h S_h² / n`.
* `Neyman.prop_sub_neyman`: the gain of Neyman over proportional allocation is
  `(∑ W_h (S_h - S̄)²) / n` with `S̄ = ∑ W_h S_h`, the weighted spread of the stratum standard
  deviations.

## References

* J. Neyman, *On the two different aspects of the representative method*, J. R. Stat. Soc. 97
  (1934), 558–625.
* W. G. Cochran, *Sampling Techniques*, 3rd ed., §5.5.
-/

open Finset

namespace Neyman

variable {ι : Type*} (s : Finset ι)

/-- The variance of the stratified mean for the allocation `m`. -/
noncomputable def V (W S m : ι → ℝ) : ℝ := ∑ h ∈ s, W h ^ 2 * S h ^ 2 / m h

/-- **Neyman's lower bound** (Titu / Cauchy–Schwarz). -/
theorem var_ge (W S m : ι → ℝ) (hm : ∀ h ∈ s, 0 < m h) :
    (∑ h ∈ s, W h * S h) ^ 2 / ∑ h ∈ s, m h ≤ V s W S m := by
  have := sq_sum_div_le_sum_sq_div s (fun h => W h * S h) hm
  simpa [V, mul_pow] using this

/-- The Neyman allocation. -/
noncomputable def neyman (n : ℝ) (W S : ι → ℝ) (h : ι) : ℝ :=
  n * (W h * S h) / ∑ k ∈ s, W k * S k

theorem sum_neyman {n : ℝ} {W S : ι → ℝ} (hpos : 0 < ∑ k ∈ s, W k * S k) :
    ∑ h ∈ s, neyman s n W S h = n := by
  simp only [neyman, ← sum_div, ← mul_sum]
  field_simp

/-- **Neyman allocation is optimal.** -/
theorem var_neyman {n : ℝ} (hn : 0 < n) {W S : ι → ℝ} (hWS : ∀ h ∈ s, 0 < W h * S h) :
    V s W S (neyman s n W S) = (∑ h ∈ s, W h * S h) ^ 2 / n := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [V]
  have hpos : 0 < ∑ k ∈ s, W k * S k := sum_pos hWS hne
  have e : ∀ h ∈ s, W h ^ 2 * S h ^ 2 / neyman s n W S h =
      (W h * S h) * (∑ k ∈ s, W k * S k) / n := by
    intro h hh
    have := (hWS h hh).ne'
    simp only [neyman]
    field_simp
  rw [V, sum_congr rfl e, ← sum_div, ← sum_mul, sq]

/-- Proportional allocation. -/
theorem var_prop {n : ℝ} (hn : 0 < n) {W S : ι → ℝ} (hW : ∀ h ∈ s, 0 < W h) :
    V s W S (fun h => n * W h) = (∑ h ∈ s, W h * S h ^ 2) / n := by
  rw [V, sum_div]
  refine sum_congr rfl fun h hh => ?_
  have := (hW h hh).ne'
  field_simp

/-- **The gain of Neyman over proportional allocation.** -/
theorem prop_sub_neyman {n : ℝ} (hn : 0 < n) {W S : ι → ℝ} (hW : ∀ h ∈ s, 0 < W h)
    (hW1 : ∑ h ∈ s, W h = 1) (hWS : ∀ h ∈ s, 0 < W h * S h) :
    V s W S (fun h => n * W h) - V s W S (neyman s n W S) =
      (∑ h ∈ s, W h * (S h - ∑ k ∈ s, W k * S k) ^ 2) / n := by
  rw [var_prop s hn hW, var_neyman s hn hWS, ← sub_div]
  congr 1
  set m := ∑ k ∈ s, W k * S k
  have e : ∀ h, W h * (S h - m) ^ 2 = W h * S h ^ 2 - 2 * m * (W h * S h) + m ^ 2 * W h :=
    fun h => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hW1]
  ring

/-- Hence Neyman allocation is never worse than proportional allocation. -/
theorem neyman_le_prop {n : ℝ} (hn : 0 < n) {W S : ι → ℝ} (hW : ∀ h ∈ s, 0 < W h)
    (hW1 : ∑ h ∈ s, W h = 1) (hWS : ∀ h ∈ s, 0 < W h * S h) :
    V s W S (neyman s n W S) ≤ V s W S (fun h => n * W h) := by
  have := prop_sub_neyman s hn hW hW1 hWS
  have : 0 ≤ (∑ h ∈ s, W h * (S h - ∑ k ∈ s, W k * S k) ^ 2) / n :=
    div_nonneg (sum_nonneg fun h hh => mul_nonneg (hW h hh).le (sq_nonneg _)) hn.le
  linarith

end Neyman
