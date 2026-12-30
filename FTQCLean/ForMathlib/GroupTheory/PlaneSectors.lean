/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.PlaneTranslations

/-!
# Two disjoint images of a small frequency sector

Near the origin on the character circle, the shears `(a,b) ↦ (a,b±4a)`
send the horizontal sector into the vertical one, with disjoint images.
Chord lengths suffice, with no choice of representatives modulo `p`.
This is a finite form of the sector argument for relative property (T)
of the integral affine group, after Burger and Shalom.
-/

open Finset ZMod

namespace CayleyFamily.Plane

noncomputable section

variable {p : ℕ} [NeZero p] {a b : ZMod p}

theorem gap_double (a : ZMod p) :
    gap a * (2 - gap a) ≤ gap (2 * a) ∧ gap (2 * a) ≤ 2 * gap a := by
  rw [two_mul,two_mul]
  refine ⟨?_,gap_add a a⟩
  have h : (2 : ℝ) ≤ ‖stdAddChar a + 1‖ + gap a := by
    have h := norm_sub_le (stdAddChar a + (1 : ℂ)) (stdAddChar a - 1)
    rwa [show stdAddChar a + 1 - (stdAddChar a - 1) = (2 : ℂ) by ring,
      Complex.norm_ofNat] at h
  have he : stdAddChar (a + a) - 1 = (stdAddChar a - 1) * (stdAddChar a + 1) := by
    rw [AddChar.map_add_eq_mul]
    ring
  conv_rhs => rw [gap,he,norm_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (gap_nonneg a)

theorem gap_four_eight (ha : 0 < gap a) (hu : gap a ≤ 1 / 4) :
    2 * gap a < gap (4 * a) ∧ 2 * gap a < gap (8*a) := by
  obtain ⟨h₂,h₂'⟩ := gap_double a
  obtain ⟨h₄,h₄'⟩ := gap_double (2*a)
  have h₈ := (gap_double (4 * a)).1
  rw [show 2 * (2*a) = 4 * a by ring] at h₄ h₄'
  rw [show 2 * (4 * a) = 8*a by ring] at h₈
  have h : 7/4 * gap a ≤ gap (2*a) := by nlinarith
  have h' : 3/2 * gap (2*a) ≤ gap (4 * a) := by
    nlinarith [gap_nonneg (2*a)]
  refine ⟨by linarith,?_⟩
  nlinarith [gap_nonneg (4 * a)]

/-- The small horizontal sector includes its two diagonal boundaries. -/
def small (a b : ZMod p) : Prop := 0 < gap a ∧ gap a ≤ 1 / 4 ∧ gap b ≤ gap a

instance (a b : ZMod p) : Decidable (small a b) := by unfold small; infer_instance

theorem shifted_high (h : small a (b - 4 * a)) : gap a < gap b := by
  have hsub : gap (4 * a) ≤ gap b + gap (b - 4 * a) := by
    simpa only [gap_neg,show b + -(b - 4 * a) = 4 * a by ring] using gap_add b (-(b - 4 * a))
  linarith only [hsub,(gap_four_eight h.1 h.2.1).1,h.2.2]

theorem shifted_high_neg (h : small a (b - (-4) * a)) : gap a < gap b := by
  have hsub : gap (4 * a) ≤ gap b + gap (b - (-4) * a) := by
    simpa only [gap_neg,show b + -(b - (-4) * a) = -(4 * a) by ring]
      using gap_add b (-(b - (-4) * a))
  linarith only [hsub,(gap_four_eight h.1 h.2.1).1,h.2.2]

theorem shifted_disjoint (h : small a (b - 4 * a)) (h' : small a (b - (-4) * a)) : False := by
  have e := gap_add (b - (-4) * a) (-(b - 4 * a))
  rw [gap_neg,show b - (-4) * a + -(b - 4 * a) = 8*a by ring] at e
  linarith only [e,(gap_four_eight h.1 h.2.1).2,h.2.2,h'.2.2]

/-- Total mass on a specified subset of the frequency plane. -/
def portion (P : ZMod p → ZMod p → Prop) [∀ a b, Decidable (P a b)]
    (m : ZMod p → ZMod p → ℝ) := ∑ a, ∑ b, if P a b then m a b else 0

def high (a b : ZMod p) := gap a < gap b

instance (a b : ZMod p) : Decidable (high a b) := by unfold high; infer_instance

def imageSector (r a b : ZMod p) := small a (b - r*a)

instance (r a b : ZMod p) : Decidable (imageSector r a b) := by
  unfold imageSector
  infer_instance

theorem images_le {m : ZMod p → ZMod p → ℝ} (hm : ∀ a b, 0 ≤ m a b) :
    portion (imageSector 4) m + portion (imageSector (-4)) m ≤ portion high m := by
  unfold portion
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  unfold imageSector high
  by_cases hl : small a (b - 4 * a)
  · have hr : ¬small a (b - (-4) * a) := shifted_disjoint hl
    simp only [hl,hr,shifted_high hl,ite_true,ite_false,add_zero,le_refl]
  by_cases hr : small a (b - (-4) * a)
  · simp only [hl,hr,shifted_high_neg hr,ite_true,ite_false,zero_add,le_refl]
  simp only [hl,hr,ite_false,add_zero]
  split
  · exact hm _ _
  · exact le_rfl

variable {G : Type*} [Group G] [Fintype G] {τ : ZMod p → ZMod p → G}

theorem portion_shear {s : G} {r : ZMod p} (hs : Shear τ s r) (w : G → ℝ) :
    portion small (mass τ w) ≤ 3/2 * portion (imageSector r) (mass τ w) +
      3 * ((p : ℝ)^4 * movement w s) := by
  rw [← mass_change_total (τ := τ),portion,portion,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (r*a))
    (fun b => if imageSector r a b then mass τ w a b else 0),mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  simp only [Equiv.coe_addRight,imageSector,add_sub_cancel_right]
  split
  · exact mass_shear hs w a b
  · rw [mul_zero,zero_add]
    exact mul_nonneg (by norm_num) (mass_nonneg _ _ _ _)

theorem small_le {s t : G} (hs : Shear τ s 4) (ht : Shear τ t (-4)) (w : G → ℝ) :
    4 * portion small (mass τ w) ≤ 3 * portion high (mass τ w) +
      6 * (p : ℝ)^4 * (movement w s + movement w t) := by
  linarith only [portion_shear hs w,portion_shear ht w,images_le (mass_nonneg τ w)]

end

end CayleyFamily.Plane
