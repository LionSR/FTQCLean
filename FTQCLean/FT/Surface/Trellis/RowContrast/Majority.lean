/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Exponent

/-!
# Exact binomial form of the single-row obstruction

For a visible flip rate at most one half, the overlap is twice
the probability of a strict majority of errors plus the tie
probability. This is the binary experiment on one row. The full
circuit may contain still less information about the input.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {p : ℝ} {w : ℕ}

theorem tilt (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (R : Finset (Fin w)) (h : R.card ≤ Rᶜ.card) :
    weight p Rᶜ ≤ weight p R := by
  have r : R.card ≤ w := (card_le_univ _).trans_eq (Fintype.card_fin w)
  rw [card_compl, Fintype.card_fin] at h
  rw [powers, powers, card_compl, Fintype.card_fin, Nat.sub_sub_self r]
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h
  rw [e, pow_add, pow_add, mul_right_comm (p ^ R.card) (p ^ k), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (by linarith) k)
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _))

noncomputable def loss (w j : ℕ) : ℝ :=
  if w < 2 * j then 1 else if w = 2 * j then 1 / 2 else 0

noncomputable def majority (p : ℝ) (w : ℕ) :=
  ∑ j ∈ range (w + 1), (w.choose j : ℝ) * (p ^ j * (1 - p) ^ (w - j) * loss w j)

theorem binomial (p : ℝ) (w : ℕ) :
    ∑ R : Finset (Fin w), weight p R * loss w R.card = majority p w := by
  have e := sum_powerset_apply_card (x := (univ : Finset (Fin w)))
    (fun j => p ^ j * (1 - p) ^ (w - j) * loss w j)
  simpa only [powers, majority, powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul] using e

theorem overlap_majority (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (w : ℕ) :
    overlap p w = 2 * majority p w := by
  have e (R : Finset (Fin w)) : min (weight p R) (weight p Rᶜ) =
      weight p R * loss w R.card + weight p Rᶜ * loss w Rᶜ.card := by
    have a : Rᶜ.card + R.card = w := by simp
    have b : Rᶜᶜ = R := compl_compl _
    rcases lt_trichotomy R.card Rᶜ.card with h|h|h
    · rw [min_eq_right (tilt hp hu R h.le)]
      simp [loss, show ¬ w < 2 * R.card by omega, show w ≠ 2 * R.card by omega,
        show w < 2 * Rᶜ.card by omega]
    · have z : weight p R = weight p Rᶜ := by rw [powers, powers, h]
      rw [z, h, min_self, loss, ite_eq_right (by omega), ite_eq_left (by omega)]
      ring
    have u := tilt hp hu Rᶜ (by rw [b]; exact h.le)
    rw [b] at u
    rw [min_eq_left u]
    simp [loss, show w < 2 * R.card by omega, show ¬ w < 2 * Rᶜ.card by omega,
      show w ≠ 2 * Rᶜ.card by omega]
  have eq : (∑ R : Finset (Fin w), weight p Rᶜ * loss w Rᶜ.card) = majority p w :=
    ((complement _).sum_comp (fun R => weight p R * loss w R.card)).trans (binomial p w)
  rw [overlap_sum]
  simp_rw [e, sum_add_distrib, binomial, eq, two_mul]

end SurfaceComputation.ToggleLaw
