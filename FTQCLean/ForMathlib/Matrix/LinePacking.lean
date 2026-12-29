/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.Reflections

/-!
# Packing tests on matrix lines

Two elementary Hilbert–Schmidt bounds. If a line has an orthogonal orbit
with the same overlap against a fixed matrix, the test loses the orbit
size. Conversely, averaging the matrices being tested costs only the
number of potentially nonzero entries per row of their Gram matrix.
-/

open Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {ι I H : Type} [Fintype ι]

local notation "M" => Matrix ι ι ℂ

theorem hsPair_sum_left (s : Finset H) (X : H → M) (Y : M) :
    hsPair (∑ x ∈ s, X x) Y = ∑ x ∈ s, hsPair (X x) Y := by
  simp only [hsPair, conjTranspose_sum, Matrix.sum_mul, trace_sum]

theorem hsPair_sum_right (s : Finset H) (X : M) (Y : H → M) :
    hsPair X (∑ y ∈ s, Y y) = ∑ y ∈ s, hsPair X (Y y) := by
  simp only [hsPair, Matrix.mul_sum, trace_sum]

/-- Bessel's inequality for equally weighted orthogonal targets. -/
theorem lineWeight_orthogonal (Z X : M) (s : Finset H) (Y : H → M)
    (hs : ∀ x ∈ s, hsPair (Y x) X = hsPair Z X)
    (hd : ∀ x ∈ s, hsPair (Y x) (Y x) = hsPair Z Z)
    (ho : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → hsPair (Y x) (Y y) = 0) :
    (s.card : ℝ) * lineWeight Z X ≤ ‖X‖ ^ 2 := by
  by_cases h : s.card = 0
  · simp [h]
  by_cases hz : Z = 0
  · simp [hz, lineWeight]
  have hnorm : ‖∑ x ∈ s, Y x‖ ^ 2 = s.card * ‖Z‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← hsPair_self, hsPair_sum_left, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← hsPair_self, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by
      rw [hsPair_sum_right, sum_eq_single_of_mem x hx (ho x hx), hd x hx]
  have hcs := pow_le_pow_left₀ (norm_nonneg _) (norm_hsPair_le (∑ x ∈ s, Y x) X) 2
  rw [hsPair_sum_left, sum_congr rfl hs, sum_const, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, mul_pow, mul_pow, hnorm] at hcs
  rw [lineWeight, ← mul_div_assoc, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)]
  apply le_of_mul_le_mul_left _ (show 0 < (s.card : ℝ) by positivity)
  convert hcs using 1 <;> ring

variable [Fintype I] [Fintype H]

private theorem gram_entry_le (X Y : I → M) {T : ℝ}
    (hx : ∑ i, ‖X i‖ ^ 2 ≤ T) (hy : ∑ i, ‖Y i‖ ^ 2 ≤ T) :
    (∑ i, hsPair (X i) (Y i)).re ≤ T := by
  rw [Complex.re_sum]
  have h : ∀ i, 2 * (hsPair (X i) (Y i)).re ≤ ‖X i‖ ^ 2 + ‖Y i‖ ^ 2 := by
    intro i
    have hb := (Complex.re_le_norm _).trans (norm_hsPair_le (X i) (Y i))
    nlinarith only [hb, sq_nonneg (‖X i‖ - ‖Y i‖)]
  have he := sum_le_sum (s := univ) fun i _ => h i
  rw [← Finset.mul_sum, sum_add_distrib] at he
  linarith only [he, hx, hy]

private theorem gram_sum (Y : H → I → M) :
    (∑ i, ‖∑ x, Y x i‖ ^ 2) = ∑ x, ∑ y, (∑ i, hsPair (Y x i) (Y y i)).re := by
  have he (i : I) : ‖∑ x, Y x i‖ ^ 2 = ∑ x, ∑ y, (hsPair (Y x i) (Y y i)).re := by
    rw [← Complex.ofReal_re (‖∑ x, Y x i‖ ^ 2), ← hsPair_self, hsPair_sum_left, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hsPair_sum_right, Complex.re_sum]
  simp only [he, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

/-- Average over any copies with the same overlap against the target on
each branch. The Gram entries retain their signs. -/
theorem lineWeight_gram (Z X : I → M) (Y : H → I → M)
    (hs : ∀ x i, hsPair (Z i) (Y x i) = hsPair (Z i) (X i)) :
    (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) * ∑ i, lineWeight (Z i) (X i)) ≤
      ∑ x, ∑ y, (∑ i, hsPair (Y x i) (Y y i)).re := by
  rw [← gram_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => le_trans ?_ (lineWeight_le (Z i) _)
  simp only [lineWeight, hsPair_sum_right, hs, sum_const, card_univ, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast]
  exact le_of_eq (by ring)

/-- Suppose every copy of a family preserves its pairing with the target.
If each Gram row of the copies has at most `a` potentially nonzero entries,
the total test weight is bounded by `a / |H|` times the energy per copy. -/
theorem lineWeight_sparse_gram [Nonempty H] (Z : M) (X : I → M) (Y : H → I → M)
    {T : ℝ} (hT : ∀ x, ∑ i, ‖Y x i‖ ^ 2 ≤ T)
    (hs : ∀ x i, hsPair Z (Y x i) = hsPair Z (X i))
    (D : H → Finset H) {a : ℕ} (ha : ∀ x, (D x).card = a)
    (hz : ∀ x y, y ∉ D x → (∑ i, hsPair (Y x i) (Y y i)) = 0) :
    (Fintype.card H : ℝ) * (∑ i, lineWeight Z (X i)) ≤ a * T := by
  classical
  let n : ℝ := Fintype.card H
  apply le_of_mul_le_mul_left _ (show 0 < n from Nat.cast_pos.mpr Fintype.card_pos)
  calc
    _ ≤ ∑ x, ∑ y, (∑ i, hsPair (Y x i) (Y y i)).re :=
      lineWeight_gram (fun _ => Z) X Y hs
    _ ≤ ∑ _ : H, (a : ℝ) * T := by
      refine sum_le_sum fun x _ => ?_
      calc
        _ = ∑ y ∈ D x, (∑ i, hsPair (Y x i) (Y y i)).re :=
          (sum_subset (subset_univ _) fun y _ hy => by rw [hz x y hy, Complex.zero_re]).symm
        _ ≤ ∑ _ ∈ D x, T := sum_le_sum fun y _ => gram_entry_le _ _ (hT x) (hT y)
        _ = _ := by rw [sum_const, ha, nsmul_eq_mul]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Matrix
