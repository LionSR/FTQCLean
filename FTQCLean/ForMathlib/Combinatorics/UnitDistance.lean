/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KovariSosTuran
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

/-!
# Erdős's unit-distance bound

**Theorem** (`UnitDistance.unit_distance_le`; Erdős 1946). A set of `m` points in the plane
determines at most `m/2 + m^{3/2}` pairs at distance `1`.

**Proof.** Two distinct unit circles meet in at most two points
(`UnitDistance.not_three_common`), so the unit-distance graph contains no `K_{2,3}`. The
Kővári–Sós–Turán count (`KovariSosTuran.sum_choose_le`) gives `∑ₓ C(dₓ, 2) ≤ 2 C(m, 2)`, and
Cauchy–Schwarz turns this into `D² ≤ m D + 2m³` for the number `D = ∑ₓ dₓ` of ordered
unit-distance pairs (`UnitDistance.sq_le`).

The exponent `3/2` was improved to `4/3` by Spencer, Szemerédi and Trotter (1984); the truth
is conjectured to be `m^{1 + o(1)}`.

## References

* P. Erdős, *On sets of distances of n points*, Amer. Math. Monthly 53 (1946).
* J. Pach and P. K. Agarwal, *Combinatorial Geometry*, Chapter 10.
-/

open Finset

namespace UnitDistance

/-- The squared distance `|u - v|²` in the plane. -/
def sq (u v : ℝ × ℝ) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- The algebra behind `not_three_common`, in coordinates relative to `x`: with `u = b - a`,
`w = x - a` and `v = z - x`, a second common point `z ≠ x` of the two circles is
`z = x + T u^⊥` with `T` determined by `u` and `w`. -/
theorem second_point {u₁ u₂ w₁ w₂ v₁ v₂ : ℝ} (hu : 0 < u₁ ^ 2 + u₂ ^ 2)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) (hxa : w₁ ^ 2 + w₂ ^ 2 = 1)
    (hxb : (w₁ - u₁) ^ 2 + (w₂ - u₂) ^ 2 = 1) (hza : (w₁ + v₁) ^ 2 + (w₂ + v₂) ^ 2 = 1)
    (hzb : (w₁ + v₁ - u₁) ^ 2 + (w₂ + v₂ - u₂) ^ 2 = 1) :
    v₁ = -u₂ * (-2 * (w₂ * u₁ - w₁ * u₂) / (u₁ ^ 2 + u₂ ^ 2)) ∧
      v₂ = u₁ * (-2 * (w₂ * u₁ - w₁ * u₂) / (u₁ ^ 2 + u₂ ^ 2)) := by
  have horth : v₁ * u₁ + v₂ * u₂ = 0 := by linear_combination (hza - hzb - hxa + hxb) / 2
  have hcirc : v₁ ^ 2 + v₂ ^ 2 + 2 * (v₁ * w₁ + v₂ * w₂) = 0 := by
    linear_combination hza - hxa
  have hE := hu.ne'
  obtain ⟨t, ht⟩ : ∃ t, t = (u₁ * v₂ - u₂ * v₁) / (u₁ ^ 2 + u₂ ^ 2) := ⟨_, rfl⟩
  have hv₁ : v₁ = -t * u₂ := by
    rw [ht]; field_simp; linear_combination u₁ * horth
  have hv₂ : v₂ = t * u₁ := by
    rw [ht]; field_simp; linear_combination u₂ * horth
  have ht0 : t ≠ 0 := by
    rintro rfl
    rcases hv with h | h
    · exact h (by simpa using hv₁)
    · exact h (by simpa using hv₂)
  have htval : t * (u₁ ^ 2 + u₂ ^ 2) = -2 * (w₂ * u₁ - w₁ * u₂) := by
    rw [hv₁, hv₂] at hcirc
    have : t * (t * (u₁ ^ 2 + u₂ ^ 2) + 2 * (w₂ * u₁ - w₁ * u₂)) = 0 := by
      linear_combination hcirc
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ht0
    · linarith
  have htv : t = -2 * (w₂ * u₁ - w₁ * u₂) / (u₁ ^ 2 + u₂ ^ 2) := by
    rw [eq_div_iff hE]; exact htval
  rw [← htv]
  exact ⟨by rw [hv₁]; ring, by rw [hv₂]; ring⟩

/-- **Two unit circles meet in at most two points**: if `a ≠ b`, there are no three distinct
points at distance `1` from both `a` and `b`. -/
theorem not_three_common {a b z₁ z₂ z₃ : ℝ × ℝ} (hab : a ≠ b) (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃)
    (h23 : z₂ ≠ z₃) (ha₁ : sq z₁ a = 1) (ha₂ : sq z₂ a = 1) (ha₃ : sq z₃ a = 1)
    (hb₁ : sq z₁ b = 1) (hb₂ : sq z₂ b = 1) (hb₃ : sq z₃ b = 1) : False := by
  simp only [sq] at *
  have hu : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    exact hab (Prod.ext (by linarith) (by linarith))
  have hv : ∀ z : ℝ × ℝ, z₁ ≠ z → z.1 - z₁.1 ≠ 0 ∨ z.2 - z₁.2 ≠ 0 := by
    intro z hz
    by_contra h
    push Not at h
    exact hz (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
  have key : ∀ z : ℝ × ℝ, z₁ ≠ z → (z.1 - a.1) ^ 2 + (z.2 - a.2) ^ 2 = 1 →
      (z.1 - b.1) ^ 2 + (z.2 - b.2) ^ 2 = 1 →
      z.1 - z₁.1 = -(b.2 - a.2) * (-2 * ((z₁.2 - a.2) * (b.1 - a.1) - (z₁.1 - a.1) *
        (b.2 - a.2)) / ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)) ∧
      z.2 - z₁.2 = (b.1 - a.1) * (-2 * ((z₁.2 - a.2) * (b.1 - a.1) - (z₁.1 - a.1) *
        (b.2 - a.2)) / ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)) := by
    intro z hz hza hzb
    refine second_point hu (hv z hz) ha₁ ?_ ?_ ?_
    · linear_combination hb₁
    · linear_combination hza
    · linear_combination hzb
  obtain ⟨h₂₁, h₂₂⟩ := key z₂ h12 ha₂ hb₂
  obtain ⟨h₃₁, h₃₂⟩ := key z₃ h13 ha₃ hb₃
  exact h23 (Prod.ext (by linarith) (by linarith))

variable (P : Finset (ℝ × ℝ))

open Classical in
/-- The unit-distance neighbours of `x` within `P`. -/
noncomputable def N (x : P) : Finset P := univ.filter fun y => sq x.1 y.1 = 1

/-- The number of ordered pairs of points of `P` at distance `1`. -/
noncomputable def D : ℕ := ∑ x : P, #(N P x)

/-- The unit-distance graph is `K_{2,3}`-free. -/
theorem free (T : Finset P) (hT : #T = 2) : #(KovariSosTuran.common (N P) T) < 3 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT
  by_contra h
  push Not at h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    (two_lt_card (s := KovariSosTuran.common (N P) {a, b})).mp (by omega)
  simp only [KovariSosTuran.common, N, mem_filter, mem_univ, true_and, insert_subset_iff,
    singleton_subset_iff] at hx hy hz
  refine not_three_common (a := a.1) (b := b.1) (fun h => hab (Subtype.ext h))
    (fun h => hxy (Subtype.ext h)) (fun h => hxz (Subtype.ext h)) (fun h => hyz (Subtype.ext h))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hx.1
  · exact hy.1
  · exact hz.1
  · exact hx.2
  · exact hy.2
  · exact hz.2

/-- **The key inequality** `D² ≤ m D + 2 m³`. -/
theorem sq_le : (D P : ℝ) ^ 2 ≤ #P * D P + 2 * (#P : ℝ) ^ 3 := by
  classical
  have hm : Fintype.card P = #P := Fintype.card_coe P
  have hK := KovariSosTuran.sum_choose_le (N P) (s := 3) (t := 2) (free P)
  have hK' : (∑ x : P, ((#(N P x)).choose 2 : ℝ)) ≤ 2 * ((#P).choose 2 : ℝ) := by
    rw [hm] at hK; exact_mod_cast hK
  simp only [Nat.cast_choose_two] at hK'
  have hCS := sq_sum_le_card_mul_sum_sq (s := (univ : Finset P)) (f := fun x => (#(N P x) : ℝ))
  rw [card_univ, hm] at hCS
  have hsum : ∑ x : P, (#(N P x) : ℝ) ^ 2 =
      2 * ∑ x : P, (#(N P x) : ℝ) * (#(N P x) - 1) / 2 + ∑ x : P, (#(N P x) : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hD : (D P : ℝ) = ∑ x : P, (#(N P x) : ℝ) := by simp [D]
  have hm0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  rw [← hD] at hCS hsum
  rw [hsum] at hCS
  nlinarith [mul_le_mul_of_nonneg_left hK' hm0]

/-- **Erdős's unit-distance bound**: the number of ordered unit-distance pairs is at most
`m + 2 m^{3/2}`; the number of unordered pairs is at most `m/2 + m^{3/2}`. -/
theorem unit_distance_le : (D P : ℝ) ≤ #P + 2 * #P * Real.sqrt #P := by
  have h := sq_le P
  set m : ℝ := (#P : ℝ)
  set s := Real.sqrt m
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hD0 : (0 : ℝ) ≤ D P := Nat.cast_nonneg _
  by_contra hlt
  push Not at hlt
  rw [← hs] at h hlt
  -- `D > s² + 2s³` forces `D² > s² D + 2 s⁶`
  have h1 : (D P : ℝ) * (D P) > (D P) * (s ^ 2 + 2 * s ^ 2 * s) :=
    mul_lt_mul_of_pos_left hlt (by nlinarith [sq_nonneg s])
  have h2 : (D P : ℝ) * (2 * s ^ 2 * s) ≥ (s ^ 2 + 2 * s ^ 2 * s) * (2 * s ^ 2 * s) :=
    mul_le_mul_of_nonneg_right hlt.le (by positivity)
  nlinarith [pow_nonneg hs0 6, pow_nonneg hs0 3, pow_nonneg hs0 5]

end UnitDistance
