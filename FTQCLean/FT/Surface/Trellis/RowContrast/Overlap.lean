/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Product

/-!
# Overlap of a Bernoulli word and its complement

The obstruction is governed by the full overlap, not just the
event in which every one of the first w readouts flips. Every
term is at most the same geometric mean. For a balanced word
each of the two terms is at least p times that mean.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {p : ℝ} {w : ℕ}

noncomputable def overlap (p : ℝ) (w : ℕ) := 1 - contrast p (Fin w)

theorem overlap_sum (p : ℝ) (w : ℕ) :
    overlap p w = ∑ R : Finset (Fin w), min (weight p R) (weight p Rᶜ) := by
  have total : ∑ R : Finset (Fin w), weight p Rᶜ = 1 :=
    ((complement _).sum_comp (weight p)).trans (sum_faultWeight _)
  have eq (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring
  unfold overlap contrast
  simp_rw [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, total,
    show ∑ R : Finset (Fin w), weight p R = 1 from sum_faultWeight _]
  ring

noncomputable def root (p : ℝ) := Real.sqrt (p * (1 - p))

theorem square_root (hp : 0 ≤ p) (hu : p ≤ 1) :
    root p ^ 2 = p * (1 - p) :=
  Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hu))

theorem powers (p : ℝ) (R : Finset (Fin w)) :
    weight p R = p ^ R.card * (1 - p) ^ (w - R.card) := by
  simp [weight, faultWeight, card_compl]

theorem geometric (hp : 0 ≤ p) (hu : p ≤ 1) (R : Finset (Fin w)) :
    min (weight p R) (weight p Rᶜ) ≤ root p ^ w := by
  have a : 0 ≤ weight p R := faultWeight_nonneg (fun _ => hp) (fun _ => hu) R
  have b : 0 ≤ weight p Rᶜ := faultWeight_nonneg (fun _ => hp) (fun _ => hu) Rᶜ
  have t : R.card ≤ w := (card_le_univ _).trans_eq (Fintype.card_fin w)
  have e : weight p R * weight p Rᶜ = (root p ^ w) ^ 2 := by
    rw [powers, powers, card_compl, Fintype.card_fin, Nat.sub_sub_self t, ← pow_mul,
      Nat.mul_comm w 2, pow_mul, square_root hp hu, mul_pow, mul_mul_mul_comm,
      ← pow_add, ← pow_add, Nat.add_sub_of_le t, Nat.sub_add_cancel t]
  have n := pow_nonneg (Real.sqrt_nonneg (p * (1 - p))) w
  change 0 ≤ root p ^ w at n
  apply le_of_sq_le_sq _ n
  rw [sq, ← e]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min a b) a

theorem balanced (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (R : Finset (Fin w)) (h : R.card = w / 2) :
    p * root p ^ w ≤ min (weight p R) (weight p Rᶜ) := by
  have s := square_root hp (show p ≤ 1 by linarith)
  have a : 0 ≤ root p := Real.sqrt_nonneg _
  have b : root p ≤ 1 := by nlinarith
  have u := pow_nonneg a (2 * R.card)
  have e : p ^ R.card * (1 - p) ^ R.card = root p ^ (2 * R.card) := by
    rw [pow_mul, s, mul_pow]
  rw [powers, powers, card_compl, Fintype.card_fin]
  rcases (show w = 2 * R.card ∨ w = 2 * R.card + 1 by omega) with he|he
  · have n : w - R.card = R.card := by omega
    rw [n, n, e, min_self, congrArg (fun k : ℕ => root p ^ k) he]
    exact mul_le_of_le_one_left u (by linarith)
  rw [show w - R.card = R.card + 1 by omega, show w - (R.card + 1) = R.card by omega,
    pow_succ, pow_succ, ← mul_assoc, e, mul_right_comm, e,
    congrArg (fun k : ℕ => root p ^ k) he, pow_succ]
  apply le_min
  · nlinarith only [mul_le_mul_of_nonneg_left (show p * root p ≤ 1 - p by nlinarith) u]
  nlinarith only [mul_le_mul_of_nonneg_left (show p * root p ≤ p by nlinarith) u]

end SurfaceComputation.ToggleLaw
