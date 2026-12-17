/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.InformationTheory.Hamming
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The Grey–Rankin bound

A binary code `C` of length `n` is *self-complementary* if it contains the complement `x + 1` of
each of its words. Such a code has minimum distance at most `n / 2` (unless `|C| ≤ 2`), and the
Plotkin-type argument with squared inner products bounds it in the window just below `n / 2`.

**Theorem** (`GreyRankin.card_mul_le`, Grey 1962, Rankin 1962). A self-complementary binary code
of length `n` and minimum distance `d` satisfies

`|C| (n - (n - 2d)²) ≤ 8 d (n - d)`,

so `|C| ≤ 8 d (n - d) / (n - (n - 2d)²)` whenever `(n - 2d)² < n`
(`GreyRankin.card_le_div`). The bound is attained by the codes from quasi-symmetric designs and
from bent functions, and it is the binary case of Welch's bound on the maximal cross-correlation
of sequence families.

**Proof.** Map each word `x` to its sign vector `σ(x)_i = (-1)^{x_i}`, so that
`⟨σx, σy⟩ = n - 2 d(x, y)`. Expanding,

`∑_{x, y ∈ C} ⟨σx, σy⟩² = ∑_{i, j} (∑_{x ∈ C} σ(x)_i σ(x)_j)² ≥ ∑_i |C|² = n |C|²`

(`GreyRankin.sum_sq_inner_ge`). On the other hand, for fixed `x` the term `y = x` and the term
`y = x + 1` contribute `n²` each, and every other `y` has `d ≤ d(x, y) ≤ n - d` (the second because
`d(x + 1, y) = n - d(x, y) ≥ d`), so `⟨σx, σy⟩² ≤ (n - 2d)²`. Hence
`n |C|² ≤ |C| (2 n² + (|C| - 2)(n - 2d)²)`, which rearranges to the bound.

## References

* L. D. Grey, *Some bounds for error-correcting codes*, IRE Trans. Inform. Theory 8 (1962).
* R. A. Rankin, *On the minimal points of positive definite quadratic forms*, Mathematika 3
  (1956), and *The closest packing of spherical caps in n dimensions*, Proc. Glasgow Math. Assoc.
  2 (1955).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 17 §6.
-/

open Finset

namespace GreyRankin

variable {ι : Type*} [Fintype ι]

/-- The sign `(-1)^b` of a bit. -/
def sgn (b : F2) : ℝ := if b = 0 then 1 else -1

theorem sgn_mul_self (b : F2) : sgn b * sgn b = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem sgn_mul (a b : F2) : sgn a * sgn b = if a = b then 1 else -1 := by
  have key : ∀ a b : F2, a ≠ 0 → b ≠ 0 → a = b := by decide
  unfold sgn
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb; simp
  · subst ha; simp [hb, Ne.symm hb]
  · subst hb; simp [ha]
  · rw [key a b ha hb]; simp [hb]

/-- The inner product of sign vectors. -/
def inner (x y : ι → F2) : ℝ := ∑ i, sgn (x i) * sgn (y i)

theorem inner_eq (x y : ι → F2) :
    inner x y = Fintype.card ι - 2 * hammingDist x y := by
  unfold inner hammingDist
  simp only [sgn_mul]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg, mul_one]
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => x i = y i)
  rw [card_univ] at h
  have h' : (#{i | x i = y i} : ℝ) + #{i | ¬ x i = y i} = Fintype.card ι := by exact_mod_cast h
  simp only [ne_eq]
  linarith

theorem hammingDist_add_one (x : ι → F2) : hammingDist x (x + 1) = Fintype.card ι := by
  unfold hammingDist
  have : ∀ i, x i ≠ (x + 1) i := fun i => by
    simp only [Pi.add_apply, Pi.one_apply]
    generalize x i = a
    revert a; decide
  simp only [ne_eq, this, not_false_eq_true, filter_true, card_univ]

theorem hammingDist_add_one_left (x y : ι → F2) :
    hammingDist (x + 1) y = Fintype.card ι - hammingDist x y := by
  unfold hammingDist
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => x i ≠ y i)
  rw [card_univ] at h
  have : ∀ i, ((x + 1) i ≠ y i ↔ ¬ x i ≠ y i) := fun i => by
    simp only [Pi.add_apply, Pi.one_apply]
    generalize x i = a; generalize y i = b
    revert a b; decide
  simp only [this]
  omega

/-- **The lower bound.** `∑_{x, y ∈ C} ⟨σx, σy⟩² ≥ n |C|²`. -/
theorem sum_sq_inner_ge (C : Finset (ι → F2)) :
    (Fintype.card ι : ℝ) * #C ^ 2 ≤ ∑ x ∈ C, ∑ y ∈ C, inner x y ^ 2 := by
  set T : (ι → F2) → (ι → F2) → ι → ι → ℝ :=
    fun x y i j => sgn (x i) * sgn (x j) * (sgn (y i) * sgn (y j)) with hT
  have h1 : ∀ x y, inner x y ^ 2 = ∑ i, ∑ j, T x y i j := fun x y => by
    rw [inner, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hT]; ring
  have h2 : ∀ i j, (∑ x ∈ C, sgn (x i) * sgn (x j)) ^ 2 = ∑ x ∈ C, ∑ y ∈ C, T x y i j :=
    fun i j => by rw [sq, sum_mul_sum]
  have hexp : ∑ x ∈ C, ∑ y ∈ C, inner x y ^ 2 =
      ∑ i, ∑ j, (∑ x ∈ C, sgn (x i) * sgn (x j)) ^ 2 := by
    simp only [h1, h2]
    calc ∑ x ∈ C, ∑ y ∈ C, ∑ i, ∑ j, T x y i j
        = ∑ x ∈ C, ∑ i, ∑ y ∈ C, ∑ j, T x y i j :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ x ∈ C, ∑ i, ∑ j, ∑ y ∈ C, T x y i j :=
          sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ x ∈ C, ∑ j, ∑ y ∈ C, T x y i j := sum_comm
      _ = ∑ i, ∑ j, ∑ x ∈ C, ∑ y ∈ C, T x y i j :=
          sum_congr rfl fun i _ => sum_comm
  rw [hexp]
  calc (Fintype.card ι : ℝ) * #C ^ 2 = ∑ i : ι, (∑ x ∈ C, sgn (x i) * sgn (x i)) ^ 2 := by
        simp [sgn_mul_self]
    _ ≤ _ := sum_le_sum fun i _ =>
        single_le_sum (f := fun j => (∑ x ∈ C, sgn (x i) * sgn (x j)) ^ 2)
          (fun j _ => sq_nonneg _) (mem_univ i)

/-- **The Grey–Rankin bound.** A self-complementary binary code of length `n` and minimum
distance `d` satisfies `|C| (n - (n - 2d)²) ≤ 8 d (n - d)`. -/
theorem card_mul_le (C : Finset (ι → F2)) (d : ℕ) (hdn : d ≤ Fintype.card ι)
    (hcomp : ∀ x ∈ C, x + 1 ∈ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (#C : ℝ) * (Fintype.card ι - (Fintype.card ι - 2 * d) ^ 2) ≤
      8 * d * (Fintype.card ι - d) := by
  set n := Fintype.card ι with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have : d = 0 := by omega
    simp [h0, this]
  set N : ℝ := (n : ℝ) with hN
  set E : ℝ := (N - 2 * d) ^ 2 with hE
  have hne : ∀ x : ι → F2, x ≠ x + 1 := fun x h => by
    have := hammingDist_add_one x
    rw [← h, hammingDist_self] at this
    omega
  have hrow : ∀ x ∈ C, ∑ y ∈ C, inner x y ^ 2 ≤ 2 * N ^ 2 + (#C - 2) * E := by
    intro x hx
    have hx1 : x + 1 ∈ (C.erase x) := mem_erase.2 ⟨(hne x).symm, hcomp x hx⟩
    rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hx1]
    have e1 : inner x x ^ 2 = N ^ 2 := by rw [inner_eq, hammingDist_self]; simp [hN, hn]
    have e2 : inner x (x + 1) ^ 2 = N ^ 2 := by rw [inner_eq, hammingDist_add_one]; ring
    have hrest : ∑ y ∈ (C.erase x).erase (x + 1), inner x y ^ 2 ≤
        ∑ _y ∈ (C.erase x).erase (x + 1), E := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := mem_erase.1 hy
      obtain ⟨hyx, hyC⟩ := mem_erase.1 hy2
      have hD1 := hd x hx y hyC (Ne.symm hyx)
      have hD2 := hd (x + 1) (hcomp x hx) y hyC (Ne.symm hy1)
      rw [hammingDist_add_one_left] at hD2
      have hDn : hammingDist x y ≤ n := hammingDist_le_card_fintype
      have r1 : (d : ℝ) ≤ hammingDist x y := by exact_mod_cast hD1
      have r2 : (d : ℝ) + hammingDist x y ≤ N := by
        rw [hN]; exact_mod_cast (by omega : d + hammingDist x y ≤ n)
      rw [inner_eq, hE]
      exact sq_le_sq' (by linarith) (by linarith)
    have hcard : (#((C.erase x).erase (x + 1)) : ℝ) = #C - 2 := by
      rw [card_erase_of_mem hx1, card_erase_of_mem hx]
      have : 2 ≤ #C := by
        have := card_erase_add_one hx
        have := card_pos.2 ⟨_, hx1⟩
        omega
      push_cast [Nat.sub_sub, Nat.cast_sub this]
      ring
    rw [sum_const, nsmul_eq_mul, hcard] at hrest
    rw [e1, e2]
    linarith
  have hlow := sum_sq_inner_ge C
  have hup : ∑ x ∈ C, ∑ y ∈ C, inner x y ^ 2 ≤ #C * (2 * N ^ 2 + (#C - 2) * E) := by
    calc ∑ x ∈ C, ∑ y ∈ C, inner x y ^ 2 ≤ ∑ _x ∈ C, (2 * N ^ 2 + (#C - 2) * E) :=
          sum_le_sum hrow
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [← hN] at hlow
  rcases (Nat.cast_nonneg (α := ℝ) #C).eq_or_lt with hc | hc
  · rw [← hc]
    have : (d : ℝ) ≤ N := by rw [hN]; exact_mod_cast hdn
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  · have h3 : N * #C ≤ 2 * N ^ 2 + (#C - 2) * E := by
      have := hlow.trans hup
      have h4 : (#C : ℝ) * (N * #C) ≤ #C * (2 * N ^ 2 + (#C - 2) * E) := by nlinarith
      exact le_of_mul_le_mul_left h4 hc
    have hid : 2 * N ^ 2 - 2 * E = 8 * d * (N - d) := by rw [hE]; ring
    nlinarith

/-- **The Grey–Rankin bound**, division form: if `(n - 2d)² < n` then
`|C| ≤ 8 d (n - d) / (n - (n - 2d)²)`. -/
theorem card_le_div (C : Finset (ι → F2)) (d : ℕ) (hdn : d ≤ Fintype.card ι)
    (hcomp : ∀ x ∈ C, x + 1 ∈ C) (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hlt : ((Fintype.card ι : ℝ) - 2 * d) ^ 2 < Fintype.card ι) :
    (#C : ℝ) ≤ 8 * d * (Fintype.card ι - d) /
      (Fintype.card ι - (Fintype.card ι - 2 * d) ^ 2) := by
  rw [le_div_iff₀ (by linarith)]
  exact card_mul_le C d hdn hcomp hd

end GreyRankin
