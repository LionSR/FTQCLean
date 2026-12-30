/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.PlaneSectors

/-!
# A uniform relative spectral gap on a finite plane

The displacement of a real function under *any* translation in the
plane is bounded by the displacements under the two coordinate steps
and two shears. The constants are independent of the modulus and
the ambient group. This is an explicit finite-group form of the
relative property (T) argument of Burger and Shalom.
-/

open Finset ZMod

namespace CayleyFamily.Plane

noncomputable section

variable {p : ℕ} [NeZero p] {G : Type*} [Group G] [Fintype G]
  {τ : ZMod p → ZMod p → G}

private theorem cover (a b c d : ZMod p) (x : ℝ) (hx : 0 ≤ x) :
    gap (a*c + b*d) ^ 2 * x +
        12 * ((if high a b then x else 0) + if high b a then x else 0) ≤
      16 * ((if small a b then x else 0) + if small b a then x else 0) +
        256 * (gap a ^ 2 * x + gap b ^ 2 * x) := by
  have hh : (if high a b then x else 0) + (if high b a then x else 0) ≤ x := by
    unfold high
    split_ifs <;> linarith
  have hl : 0 ≤ (if small a b then x else 0) + (if small b a then x else 0) := by
    split_ifs <;> linarith
  have hg : gap (a*c + b*d) ^ 2 * x ≤ 4 * x := by
    refine mul_le_mul_of_nonneg_right ?_ hx
    nlinarith [gap_nonneg (a*c + b*d),gap_le_two (a*c + b*d)]
  have ha : 0 ≤ gap a ^ 2 * x := by positivity
  have hb : 0 ≤ gap b ^ 2 * x := by positivity
  by_cases h : 1/4 < gap a
  · have hm : (1/16) * x ≤ gap a ^ 2 * x :=
      mul_le_mul_of_nonneg_right (by nlinarith) hx
    linarith only [hg,hm,hb,hh,hl]
  by_cases h' : 1/4 < gap b
  · have hm : (1/16) * x ≤ gap b ^ 2 * x :=
      mul_le_mul_of_nonneg_right (by nlinarith) hx
    linarith only [hg,hm,ha,hh,hl]
  by_cases hz : a = 0 ∧ b = 0
  · simp [hz.1,hz.2,high,small]
  have hs : small a b ∨ small b a := by
    have hn : 0 < gap a ∨ 0 < gap b := by
      by_cases h₀ : a = 0
      · exact Or.inr (gap_pos fun hb => hz ⟨h₀,hb⟩)
      · exact Or.inl (gap_pos h₀)
    rcases le_total (gap b) (gap a) with he | he
    · exact Or.inl ⟨by rcases hn with ht|ht <;> linarith,le_of_not_gt h,he⟩
    · exact Or.inr ⟨by rcases hn with ht|ht <;> linarith,le_of_not_gt h',he⟩
  have hm : x ≤ (if small a b then x else 0) + (if small b a then x else 0) := by
    rcases hs with ht | ht
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_right (ite_nonneg hx le_rfl)
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_left (ite_nonneg hx le_rfl)
  linarith only [hg,hh,hm,ha,hb]

theorem portion_flip (P : ZMod p → ZMod p → Prop) [∀ a b, Decidable (P a b)] (w : G → ℝ) :
    portion P (mass (flip τ) w) =
      ∑ a, ∑ b, if P b a then mass τ w a b else 0 := by
  rw [portion,sum_comm]
  simp_rw [mass_flip]

private theorem total (hτ : Additive τ) (w : G → ℝ) (c d : ZMod p) :
    (p : ℝ)^4 * movement w (τ c d) +
        12 * (portion high (mass τ w) + portion high (mass (flip τ) w)) ≤
      16 * (portion small (mass τ w) + portion small (mass (flip τ) w)) +
        256 * ((p : ℝ)^4 * movement w (τ 1 0) + (p : ℝ)^4 * movement w (τ 0 1)) := by
  rw [movement_eq hτ,movement_eq hτ,movement_eq hτ,portion_flip,portion_flip,portion,portion]
  simp only [mul_one,mul_zero,add_zero,zero_add,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => cover a b c d _ (mass_nonneg τ w a b)

/-- **Relative spectral gap for a finite plane.** The two horizontal
and vertical generators shear by four. This estimate is uniform over
the coefficient ring `ℤ/pℤ` and the ambient group. -/
theorem movement_le (hτ : Additive τ) {s t : G}
    (hs : Shear τ s 4) (ht : Shear (flip τ) t 4) (w : G → ℝ) (c d : ZMod p) :
    movement w (τ c d) ≤
      256 * (movement w (τ 1 0) + movement w (τ 0 1)) +
        48 * (movement w s + movement w t) := by
  have hinv {e : ZMod p → ZMod p → G} {g : G} (h : Shear e g 4) :
      Shear e g⁻¹ (-4) := by
    intro u v
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,h (u + -4 * v) v,
      show u + -4*v + 4*v = u by ring,mul_inv_cancel_right]
  have h1 := small_le hs (hinv hs) w
  have h2 := small_le ht (hinv ht) w
  rw [movement_inv] at h1 h2
  have hp : 0 < p := NeZero.pos p
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p : ℝ) ^ 4)
  linarith only [total hτ w c d,h1,h2]

end

end CayleyFamily.Plane
