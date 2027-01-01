/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.Krawtchouk
import FTQCLean.Binary.F2

/-!
# The Delsarte linear programming bound

For every binary code `C` of length `n`, linear or not, the Krawtchouk transform of its distance
distribution is nonnegative (`Delsarte.sum_krawtchouk_nonneg`):

`∑_{x, y ∈ C} K_k(d(x, y)) ≥ 0` for every `k`.

Indeed `K_k(wt z) = ∑_{wt u = k} (-1)^{u · z}`, so the double sum is `∑_{wt u = k} (∑_{x ∈ C}
(-1)^{u · x})²`.

**The LP bound.** If `F = ∑_{k ≤ m} f_k K_k` has `f_k ≥ 0` for `k ≥ 1` and `F(i) ≤ 0`
for `d ≤ i ≤ n`, every code of minimum distance at least `d` has `|C| f_0 ≤ F(0)`
(`Delsarte.card_mul_le`): summing `F(d(x, y))` over pairs gives at least `f_0 |C|²` by the
Delsarte inequalities, and at most `|C| F(0)` since only the diagonal pairs are at distance
below `d`. With `F = (2d - n) K_0 + K_1 = 2(d - i)` this is the Plotkin bound
`|C| (2d - n) ≤ 2d` (`Delsarte.card_mul_le_of_lt`).

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips
  Res. Rep. Suppl. 10 (1973).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 17, §4.
-/

open Finset

namespace Delsarte

/-- The sign kernel `(-1)^{a b}` on `𝔽₂`. -/
def sgn (a b : F2) : ℤ := if a = 1 ∧ b = 1 then -1 else 1

theorem sgn_zero_left (b : F2) : sgn 0 b = 1 := by
  revert b
  decide

theorem sgn_zero_right (a : F2) : sgn a 0 = 1 := by
  revert a
  decide

theorem sum_sgn {a : F2} (ha : a ≠ 0) : ∑ b, sgn a b = 0 := by
  revert a
  decide

theorem sgn_neg_add (a b u : F2) : sgn (-a + b) u = sgn a u * sgn b u := by
  revert a b u
  decide

variable {ι : Type*} [Fintype ι]

/-- `K_k(wt z) = ∑_{wt u = k} (-1)^{u · z}` for binary words. -/
theorem krawtchouk_eq_sum [DecidableEq ι] (z : ι → F2) (k : ℕ) :
    (krawtchouk 1 (Fintype.card ι) k (hammingNorm z) : ℤ) =
      ∑ u : ι → F2 with hammingNorm u = k, ∏ i, sgn (z i) (u i) := by
  have h := sum_prod_eq_krawtchouk (R := ℤ) sgn sgn_zero_left sgn_zero_right
    (fun a ha => sum_sgn ha) z k
  rw [ZMod.card] at h
  rw [h]
  rfl

/-- **The Delsarte inequalities.** For every binary code `C` and every `k`,
`∑_{x, y ∈ C} K_k(d(x, y)) ≥ 0`. -/
theorem sum_krawtchouk_nonneg (C : Finset (ι → F2)) (k : ℕ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, (krawtchouk 1 (Fintype.card ι) k (hammingDist x y) : ℤ) := by
  classical
  simp only [hammingDist_eq_hammingNorm]
  simp only [krawtchouk_eq_sum]
  simp only [Pi.add_apply, Pi.neg_apply, sgn_neg_add, prod_mul_distrib]
  rw [(sum_congr rfl fun x _ => sum_comm).trans sum_comm]
  refine sum_nonneg fun u _ => ?_
  rw [← sum_mul_sum]
  exact mul_self_nonneg _

/-- **The Delsarte LP bound.** Let `F = ∑_{k ≤ m} f_k K_k` with `f_k ≥ 0` for
`k ≥ 1` and `F(i) ≤ 0` for `d ≤ i ≤ n`. Every binary code with minimum distance at least `d`
has `|C| f_0 ≤ F(0)`. -/
theorem card_mul_le (C : Finset (ι → F2)) (hC : C.Nonempty) {d : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k ∈ range (m + 1), 1 ≤ k → 0 ≤ f k)
    (hF : ∀ i, d ≤ i → i ≤ Fintype.card ι →
      ∑ k ∈ range (m + 1), f k * krawtchouk 1 (Fintype.card ι) k i ≤ 0) :
    (#C : ℝ) * f 0 ≤ ∑ k ∈ range (m + 1), f k * krawtchouk 1 (Fintype.card ι) k 0 := by
  set n := Fintype.card ι
  have hCpos : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hswap : ∑ x ∈ C, ∑ y ∈ C, ∑ k ∈ range (m + 1),
      f k * (krawtchouk 1 n k (hammingDist x y) : ℝ) =
      ∑ k ∈ range (m + 1), f k * ∑ x ∈ C, ∑ y ∈ C, (krawtchouk 1 n k (hammingDist x y) : ℝ) := by
    conv_lhs => enter [2, x]; rw [sum_comm]
    rw [sum_comm]
    simp_rw [mul_sum]
  -- lower bound from the Delsarte inequalities
  have hlow : (#C : ℝ) * #C * f 0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ k ∈ range (m + 1),
      f k * (krawtchouk 1 n k (hammingDist x y) : ℝ) := by
    rw [hswap, sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ range m,
        f (k + 1) * ∑ x ∈ C, ∑ y ∈ C, (krawtchouk 1 n (k + 1) (hammingDist x y) : ℝ) := by
      refine sum_nonneg fun k hk => ?_
      refine mul_nonneg (hf (k + 1) (by simp at hk ⊢; omega) (by omega)) ?_
      exact_mod_cast sum_krawtchouk_nonneg C (k + 1)
    have h0 : f 0 * ∑ x ∈ C, ∑ y ∈ C, (krawtchouk 1 n 0 (hammingDist x y) : ℝ) =
        (#C : ℝ) * #C * f 0 := by
      simp only [krawtchouk_zero_left, Int.cast_one, sum_const, nsmul_eq_mul, mul_one]
      ring
    linarith
  -- upper bound: only the diagonal pairs are at distance below `d`
  have hup : ∑ x ∈ C, ∑ y ∈ C, ∑ k ∈ range (m + 1),
      f k * (krawtchouk 1 n k (hammingDist x y) : ℝ) ≤
      #C * ∑ k ∈ range (m + 1), f k * (krawtchouk 1 n k 0 : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    rw [← add_sum_erase C _ hx, hammingDist_self]
    have : ∑ y ∈ C.erase x, ∑ k ∈ range (m + 1),
        f k * (krawtchouk 1 n k (hammingDist x y) : ℝ) ≤ 0 := by
      refine sum_nonpos fun y hy => ?_
      have hyx := (mem_erase.1 hy).1
      exact hF _ (hd x hx y (mem_erase.1 hy).2 (Ne.symm hyx)) hammingDist_le_card_fintype
    linarith
  have h := hlow.trans hup
  rw [mul_assoc] at h
  exact le_of_mul_le_mul_left h hCpos

/-- `K_1(i) = n - 2 i` for binary words. -/
theorem krawtchouk_one {n i : ℕ} (hi : i ≤ n) : (krawtchouk 1 n 1 i : ℝ) = n - 2 * i := by
  simp [krawtchouk, sum_range_succ, Nat.cast_sub hi]
  ring

/-- **The Plotkin bound from linear programming.** A binary code of length `n` with minimum
distance `d > n / 2` has `|C| (2d - n) ≤ 2d`. -/
theorem card_mul_le_of_lt (C : Finset (ι → F2)) {d : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) (hdn : Fintype.card ι < 2 * d) :
    (#C : ℝ) * (2 * d - Fintype.card ι) ≤ 2 * d := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  have hdn' : (Fintype.card ι : ℝ) < 2 * d := by exact_mod_cast hdn
  have h := card_mul_le C hC hd 1 (fun k => if k = 0 then (2 * d - Fintype.card ι : ℝ) else 1)
    (fun k _ hk => by simp [show k ≠ 0 by omega])
    (fun i hi hin => by
      simp only [sum_range_succ, range_one, sum_singleton, ite_true, one_ne_zero, ite_false,
        krawtchouk_zero_left, krawtchouk_one hin]
      push_cast
      have : (d : ℝ) ≤ i := by exact_mod_cast hi
      linarith)
  simp only [sum_range_succ, range_one, sum_singleton, ite_true, one_ne_zero, ite_false,
    krawtchouk_zero_left, krawtchouk_one (Nat.zero_le _)] at h
  push_cast at h
  linarith
end Delsarte
