/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# The Sylvester–Gallai theorem

**Theorem** (`SylvesterGallai.sylvester_gallai`; conjectured by Sylvester in 1893, first proved
by Gallai in 1944). Let `P` be a finite set of points in the real plane, not all on one line.
Then some line passes through exactly two points of `P`.

**Proof** (L. M. Kelly, 1948). Among all pairs of a point `p ∈ P` and a line `ℓ` through two
points of `P` with `p ∉ ℓ`, choose one minimizing the distance from `p` to `ℓ`. Suppose `ℓ`
contains three points of `P`. Let `q` be the foot of the perpendicular from `p`. Two of these
points, `x` and `y`, lie on the same side of `q`, with `x` the closer one. Then the distance
from `x` to the line `py` is smaller than the distance from `p` to `ℓ`: a contradiction.

Here points are pairs of reals. The squared distance from `z` to the line through `x ≠ y` is
`D z x y = [x, y, z]² / |y - x|²`, where `[x, y, z]` is the orientation determinant. With
`x = a + λ (b - a)` and `y = a + μ (b - a)` on `ℓ = ab`, the comparison becomes
`(λ - μ)² E² < (μ - τ)² E² + C²`, where `E = |b - a|²`, `τ E = ⟨p - a, b - a⟩` and
`C = [a, b, p] ≠ 0` (`SylvesterGallai.closer`).

## References

* L. M. Kelly, as reported by H. S. M. Coxeter, *A problem of collinear points*, Amer. Math.
  Monthly 55 (1948).
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, Chapter 11.
-/

open Finset

namespace SylvesterGallai

/-- The orientation determinant `[o, u, v]`; it vanishes iff `o, u, v` are collinear. -/
def cross3 (o u v : ℝ × ℝ) : ℝ := (u.1 - o.1) * (v.2 - o.2) - (u.2 - o.2) * (v.1 - o.1)

/-- The squared distance `|u - v|²`. -/
def sq (u v : ℝ × ℝ) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- The squared distance from `z` to the line through `x` and `y`. -/
noncomputable def D (z x y : ℝ × ℝ) : ℝ := cross3 x y z ^ 2 / sq y x

/-- The point `a + λ (b - a)`. -/
def pt (a b : ℝ × ℝ) (l : ℝ) : ℝ × ℝ := (a.1 + l * (b.1 - a.1), a.2 + l * (b.2 - a.2))

theorem sq_pos_of_ne {u v : ℝ × ℝ} (h : u ≠ v) : 0 < sq u v := by
  simp only [sq]
  by_contra hle
  push Not at hle
  have h1 : u.1 - v.1 = 0 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  have h2 : u.2 - v.2 = 0 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  exact h (Prod.ext (by linarith) (by linarith))

/-- A point collinear with `a ≠ b` is `a + λ (b - a)`. -/
theorem eq_pt {a b c : ℝ × ℝ} (hab : a ≠ b) (h : cross3 a b c = 0) :
    c = pt a b (((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) / sq b a) := by
  have hE := sq_pos_of_ne (Ne.symm hab)
  simp only [cross3] at h
  simp only [pt, sq] at hE ⊢
  refine Prod.ext ?_ ?_
  · have : ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) /
        ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (b.1 - a.1) = c.1 - a.1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hE.ne']
      linear_combination (b.2 - a.2) * h
    simp only
    linarith
  · have : ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) /
        ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (b.2 - a.2) = c.2 - a.2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hE.ne']
      linear_combination (-(b.1 - a.1)) * h
    simp only
    linarith

theorem pt_zero (a b : ℝ × ℝ) : pt a b 0 = a := by simp [pt]

theorem pt_one (a b : ℝ × ℝ) : pt a b 1 = b := by simp [pt]

/-- **Kelly's comparison**: for `x = a + λ (b - a)` and `y = a + μ (b - a)` on the same side of
the foot of `p`, with `x` closer, `x ∉ py` and `x` is closer to `py` than `p` is to `ab`. -/
theorem closer {a b p : ℝ × ℝ} (hab : a ≠ b) (hC : cross3 a b p ≠ 0) {l₁ l₂ : ℝ}
    (hl : l₁ ≠ l₂)
    (hs : 0 ≤ (l₁ * sq b a - ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2))) *
      (l₂ * sq b a - ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2))))
    (hsq : (l₁ * sq b a - ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2))) ^ 2 ≤
      (l₂ * sq b a - ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2))) ^ 2) :
    cross3 p (pt a b l₂) (pt a b l₁) ≠ 0 ∧ D (pt a b l₁) p (pt a b l₂) < D p a b := by
  have hE : 0 < sq b a := sq_pos_of_ne (Ne.symm hab)
  have hcross : cross3 p (pt a b l₂) (pt a b l₁) = (l₁ - l₂) * cross3 a b p := by
    simp only [cross3, pt]; ring
  have hS : sq (pt a b l₂) p * sq b a =
      (l₂ * sq b a - ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2))) ^ 2 +
        cross3 a b p ^ 2 := by
    simp only [sq, pt, cross3]; ring
  simp only [D]
  rw [hcross]
  generalize sq (pt a b l₂) p = S at *
  generalize sq b a = E at *
  generalize cross3 a b p = C at *
  generalize (p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2) = d at *
  have hC2 : 0 < C ^ 2 := by positivity
  refine ⟨mul_ne_zero (sub_ne_zero.mpr hl) hC, ?_⟩
  have hSpos : 0 < S := by
    have : 0 < S * E := by rw [hS]; positivity
    exact pos_of_mul_pos_left this hE.le
  rw [div_lt_div_iff₀ hSpos hE]
  have hkey : ((l₁ - l₂) * E) ^ 2 ≤ (l₂ * E - d) ^ 2 := by
    have : (l₁ - l₂) * E = (l₁ * E - d) - (l₂ * E - d) := by ring
    rw [this]
    nlinarith [sq_nonneg (l₁ * E - d), sq_nonneg (l₂ * E - d)]
  have : ((l₁ - l₂) * C) ^ 2 * E * E < C ^ 2 * (S * E) := by
    rw [hS]
    nlinarith
  nlinarith

/-- Three reals: two of them have the same (weak) sign. -/
theorem two_same_sign (s₁ s₂ s₃ : ℝ) : 0 ≤ s₁ * s₂ ∨ 0 ≤ s₁ * s₃ ∨ 0 ≤ s₂ * s₃ := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have : (s₁ * s₂) * (s₁ * s₃) * (s₂ * s₃) < 0 := by
    have := mul_pos_of_neg_of_neg h1 h2
    nlinarith
  nlinarith [sq_nonneg (s₁ * s₂ * s₃)]

/-- **The Sylvester–Gallai theorem**: a finite set of points in the plane, not all collinear,
determines a line through exactly two of its points. -/
theorem sylvester_gallai (P : Finset (ℝ × ℝ))
    (hP : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cross3 a b c ≠ 0) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∀ c ∈ P, cross3 a b c = 0 → c = a ∨ c = b := by
  classical
  -- the minimal configuration
  set Tr := (P ×ˢ P ×ˢ P).filter fun t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => cross3 t.2.1 t.2.2 t.1 ≠ 0
  have hne : Tr.Nonempty := by
    obtain ⟨a, ha, b, hb, c, hc, h⟩ := hP
    exact ⟨(c, a, b), by simp [Tr, ha, hb, hc, h]⟩
  obtain ⟨⟨p, a, b⟩, hmem, hmin⟩ := exists_min_image Tr (fun t => D t.1 t.2.1 t.2.2) hne
  simp only [Tr, mem_filter, mem_product] at hmem
  obtain ⟨⟨hp, ha, hb⟩, hC⟩ := hmem
  have hab : a ≠ b := fun h => hC (by subst h; simp [cross3])
  refine ⟨a, ha, b, hb, hab, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hcol, hca, hcb⟩ := hcon
  -- positions along `ab`
  set E := sq b a
  set d := (p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)
  set lc := ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) / E
  have hcpt : c = pt a b lc := eq_pt hab hcol
  have hlc0 : lc ≠ 0 := fun h => hca (by rw [hcpt, h, pt_zero])
  have hlc1 : lc ≠ 1 := fun h => hcb (by rw [hcpt, h, pt_one])
  -- a general step: any two of the three points on the same side give a contradiction
  have step : ∀ l₁ l₂ : ℝ, pt a b l₁ ∈ P → pt a b l₂ ∈ P → l₁ ≠ l₂ →
      0 ≤ (l₁ * E - d) * (l₂ * E - d) → False := by
    intro l₁ l₂ h₁ h₂ hl hs
    have go : ∀ m₁ m₂ : ℝ, pt a b m₁ ∈ P → pt a b m₂ ∈ P → m₁ ≠ m₂ →
        0 ≤ (m₁ * E - d) * (m₂ * E - d) → (m₁ * E - d) ^ 2 ≤ (m₂ * E - d) ^ 2 → False := by
      intro m₁ m₂ h₁ h₂ hm hs' hsq
      obtain ⟨hx, hlt⟩ := closer hab hC hm hs' hsq
      have hT : (pt a b m₁, p, pt a b m₂) ∈ Tr := by
        simp only [Tr, mem_filter, mem_product]
        exact ⟨⟨h₁, hp, h₂⟩, hx⟩
      have := hmin _ hT
      simp only at this
      linarith
    rcases le_total ((l₁ * E - d) ^ 2) ((l₂ * E - d) ^ 2) with h | h
    · exact go l₁ l₂ h₁ h₂ hl hs h
    · exact go l₂ l₁ h₂ h₁ hl.symm (by linarith [mul_comm (l₁ * E - d) (l₂ * E - d)]) h
  have hA : pt a b 0 ∈ P := by rw [pt_zero]; exact ha
  have hB : pt a b 1 ∈ P := by rw [pt_one]; exact hb
  have hCc : pt a b lc ∈ P := by rw [← hcpt]; exact hc
  rcases two_same_sign (0 * E - d) (1 * E - d) (lc * E - d) with h | h | h
  · exact step 0 1 hA hB zero_ne_one h
  · exact step 0 lc hA hCc hlc0.symm h
  · exact step 1 lc hB hCc hlc1.symm h

end SylvesterGallai
