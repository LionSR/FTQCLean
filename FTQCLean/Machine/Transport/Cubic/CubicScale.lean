/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CubicDensity

/-!
# Separating the unknown layout from the intact link moment

Young's inequality separates a scale-dependent inverse length from
the length of a surviving flight. The former depends on the final
placements but is charged to the launch sites deterministically. The
latter can be priced before knowing any of the outcomes.
-/

open Finset Real

namespace AtomArray.Transport.Cubic

variable {ι : Type*} [Fintype ι] {d t j : ℕ} {G : ℝ} {χ : Point → ℝ}

/-- Normalized third moment of a link. -/
noncomputable def moment (G : ℝ) (e : Link) : ℝ := ((length e : ℝ) / G) ^ 3

/-- Charge the source of each nontrivial link. -/
noncomputable def source (χ : Point → ℝ) (e : Link) : ℝ :=
  if e.1 = e.2 then 0 else χ e.1

/-- A sum of a shape-independent cubic moment and a length-independent
charge on occupied endpoints. -/
noncomputable def price (G : ℝ) (t : ℕ) (χ : Point → ℝ) (e : Link) : ℝ :=
  G / (3 * 2 ^ t) * (moment G e + 2 * source (fun p => 1 + χ p) e)

private theorem pay (hG : 0 < G) (e : Link)
    (h : (scale t / scale j) ^ 3 ≤ 1 + χ e.1) :
    min 1 (((2 : ℝ) ^ j)⁻¹ * length e) ≤ price G t χ e := by
  by_cases he : e.1 = e.2
  · simp [price, moment, source, length, he]
  rw [price, source, ite_eq_right he, moment]
  let x := (length e : ℝ) / G
  let y := scale t / scale j
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := div_nonneg (scale_pos t).le (scale_pos j).le
  have hh : 3 * x * y ^ 2 ≤ x ^ 3 + 2 * (1 + χ e.1) := by
    have hs := mul_nonneg (sq_nonneg (x - y)) (by positivity : 0 ≤ x + 2 * y)
    change y ^ 3 ≤ _ at h
    linarith only [hs, h]
  refine (min_le_right ..).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ G / (3 * 2 ^ t))))
  unfold x y
  rw [div_pow, scale_sq, scale_sq]
  field_simp

/-- Every dense scale is paid by a *single* third moment per link. -/
theorem local_price (pos : ι → Point) (hd : 0 < d) (hG : 0 < G) (t : ℕ) :
    LocalScale pos d t (price G t (density pos d t)) := by
  constructor
  · intro e
    apply pay hG
    rw [div_self (scale_pos t).ne', one_pow]
    exact le_add_of_nonneg_right (density_nonneg ..)
  intro j hj p hc e he
  exact pay hG e (density_near pos hd hj hc he)

theorem sum_price (G : ℝ) (t : ℕ) (χ : Point → ℝ) (E : List Link) :
    (E.map (price G t χ)).sum =
      G / (3 * 2 ^ t) * ((E.map (moment G)).sum +
        2 * (E.map (source (fun p => 1 + χ p))).sum) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, ih, price]
    ring

end AtomArray.Transport.Cubic
