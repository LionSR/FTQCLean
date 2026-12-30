/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.FinitePlaneEnergy

/-!
# Spectral contraction from bounds on individual translations

Two estimates for the right regular action of a finite group. A word
of length `m` costs at most `m²` times the largest squared displacement
of a letter. If the identity is a letter, the variance among letters
controls each of those squared displacements.
-/

open Finset

namespace CayleyFamily

noncomputable section

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

theorem movement_step (w : G → ℝ) (x y : G) {m B : ℝ} (hm : 0 < m)
    (hx : movement w x ≤ B) (hy : movement w y ≤ m ^ 2 * B) :
    movement w (x * y) ≤ (m + 1) ^ 2 * B := by
  apply le_of_mul_le_mul_left _ hm
  calc
    _ ≤ (m + 1) * (m * movement w x + movement w y) := by
      unfold movement
      rw [← sum_mul_right_eq (fun g => (w (g * y) - w g)^2) x,mul_sum,mul_sum,
        ← sum_add_distrib,mul_sum]
      refine sum_le_sum fun g _ => ?_
      rw [mul_assoc g x y]
      linarith only [sq_nonneg (m * (w (g*x) - w g) - (w (g * (x*y)) - w (g*x)))]
    _ ≤ (m + 1) * (m * B + m ^ 2 * B) := by gcongr
    _ = _ := by ring

/-- A mean-zero function has mean squared displacement twice its energy. -/
theorem sum_movement (w : G → ℝ) (hw : ∑ g, w g = 0) :
    ∑ x, movement w x = (Fintype.card G : ℝ) * (2 * ∑ g, w g ^ 2) := by
  have hz : ∑ x, ∑ g, 2 * w (g * x) * w g = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun g _ => ?_
    rw [← sum_mul,← mul_sum]
    have he : ∑ x, w (g*x) = ∑ x, w x := Equiv.sum_comp (Equiv.mulLeft g) w
    rw [he,hw,mul_zero,zero_mul]
  unfold movement
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_mul_right_eq (fun g => w g ^ 2),
    hz,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem movement_dominates (w : G → ℝ) (hw : ∑ g, w g = 0) {B : ℝ}
    (h : ∀ x, movement w x ≤ B) : 2 * ∑ g, w g ^ 2 ≤ B := by
  have hh := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_movement w hw,sum_const,card_univ,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

private theorem spread (f : ι → ℝ) (i j : ι) :
    Fintype.card ι * (f i - f j) ^ 2 ≤
      2 * (Fintype.card ι * ∑ l, f l ^ 2 - (∑ l, f l)^2) := by
  classical
  let N := (Fintype.card ι : ℝ)
  let S := ∑ l, f l
  let v l := (N * f l - S) ^ 2
  have hi : Nonempty ι := ⟨i⟩
  have hN : 0 < N := by unfold N; positivity
  have he : ∑ l, v l = N * (N * ∑ l, f l ^ 2 - S ^ 2) := by
    simp only [v,sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
      nsmul_eq_mul,← sum_mul,← mul_sum]
    unfold N S
    ring
  have hh : (N * f i - N * f j) ^ 2 ≤ 2 * ∑ l, v l := by
    by_cases hij : i = j
    · rw [hij,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
    have hv : v i + v j ≤ ∑ l, v l := by
      rw [← sum_pair hij]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    dsimp only [v] at hv
    linarith only [hv,sq_nonneg (N*f i + N*f j - 2*S)]
  rw [he,← mul_sub,mul_pow] at hh
  apply le_of_mul_le_mul_left _ hN
  change N * (N * (f i - f j)^2) ≤ N * (2 * (N * ∑ l, f l ^ 2 - S ^ 2))
  linarith only [hh]

/-- A single letter relative to the identity costs at most twice the
energy deficit divided by the degree. -/
theorem movement_spread (a : ι → G) {o : ι} (ho : a o = 1) (w : G → ℝ) (i : ι) :
    Fintype.card ι * movement w (a i) ≤
      2 * ((Fintype.card ι : ℝ) ^ 2 * ∑ g, w g ^ 2 - ∑ g, (∑ j, w (g * a j)) ^ 2) := by
  have h := sum_le_sum (s := univ) fun g _ => spread (fun j => w (g * a j)) i o
  simp only [ho,mul_one,← mul_sum,sum_sub_distrib] at h
  have he : ∑ g, ∑ j, w (g * a j) ^ 2 = Fintype.card ι * ∑ g, w g ^ 2 := by
    rw [sum_comm]
    simp only [sum_mul_right_eq (fun g => w g ^ 2),sum_const,card_univ,nsmul_eq_mul]
  rw [he,← mul_assoc,← sq] at h
  exact h

end

end CayleyFamily
