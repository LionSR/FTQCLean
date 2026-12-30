/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counting jumps of a ceiling on a rational grid

On `n` consecutive points of spacing `m/n`, increasing the
intercept by `m*j/n` increases the sum of ceilings by exactly
`m*j`. Rounding `j` in the two directions gives an error of
at most `m` for counting ceiling jumps, uniformly in the
intercept. No coprimality is needed.
-/

open Finset

namespace CeilingGrid

/-- Length of an interval clipped to the unit interval. -/
noncomputable def clip (d : ℝ) : ℝ := min 1 (max 0 d)

theorem clip_mem (d : ℝ) : clip d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clip_le_add {a b c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b + c) :
    clip a ≤ clip b + c := by
  unfold clip
  rw [min_add, max_add]
  exact min_le_min (by linarith) (max_le_max (by linarith) hab)

/-- Affine grid with total displacement `m` across `n` steps. -/
noncomputable def grid (m n : ℕ) (x : ℝ) (i : ℕ) := x + m * (i : ℝ) / n

noncomputable def stairs (m n : ℕ) (x : ℝ) (i : ℕ) : ℝ := ⌈grid m n x i⌉

variable {m n : ℕ} {x y : ℝ}

theorem shift (hn : 0 < n) (m : ℕ) (x : ℝ) (j : ℕ) :
    ∑ i ∈ range n, (stairs m n (x + m * (j : ℝ) / n) i - stairs m n x i) =
      (m : ℝ) * j := by
  have ha (i : ℕ) : stairs m n (x + m * (j : ℝ) / n) i = stairs m n x (j + i) := by
    unfold stairs grid
    rw [Nat.cast_add, mul_add, add_div, add_assoc]
  have hb (i : ℕ) : stairs m n x (n + i) = stairs m n x i + m := by
    have he : grid m n x (n + i) = grid m n x i + m := by
      unfold grid
      rw [Nat.cast_add, mul_add, add_div, mul_div_cancel_right₀ _ (by positivity)]
      ring
    rw [stairs, he, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]
    rfl
  have hh := (sum_range_add (stairs m n x) j n).symm.trans
    ((congrArg (fun t => ∑ i ∈ range t, stairs m n x i) (Nat.add_comm j n)).trans
      (sum_range_add (stairs m n x) n j))
  simp only [hb, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hh
  simp only [ha, sum_sub_distrib]
  linarith only [hh]

theorem stairs_mono (m n : ℕ) (h : x ≤ y) (i : ℕ) : stairs m n x i ≤ stairs m n y i :=
  Int.cast_le.mpr (Int.ceil_mono (add_le_add_left h _))

/-- There are `n` points, even when the period is shorter. -/
theorem discrepancy (hn : 0 < n) (hm : 0 < m) (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    |∑ i ∈ range n, (stairs m n (x + d) i - stairs m n x i) - n * d| ≤ (m : ℝ) := by
  let j := ⌊n * d / m⌋₊
  have hl : (m : ℝ) * j ≤ n * d := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hu : n * d < (m : ℝ) * ((j : ℝ) + 1) := by
    rw [mul_comm (m : ℝ)]
    exact (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have bound {a b : ℝ} (hab : a ≤ b) :
      ∑ i ∈ range n, (stairs m n (x + a) i - stairs m n x i) ≤
        ∑ i ∈ range n, (stairs m n (x + b) i - stairs m n x i) :=
    sum_le_sum fun i _ => sub_le_sub_right (stairs_mono m n (add_le_add_right hab x) i) _
  have ha := bound (a := m * (j : ℝ) / n) (b := d)
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [hl]))
  have hb := bound (a := d) (b := m * ((j + 1 : ℕ) : ℝ) / n)
    ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith only [hu]))
  rw [shift hn] at ha hb
  push_cast at hb
  rw [abs_le]
  constructor <;> linarith only [ha, hb, hl, hu]

private theorem jump (x d : ℝ) :
    (if ⌈x⌉ < ⌈x + d⌉ then (1 : ℝ) else 0) = (⌈x + clip d⌉ : ℝ) - ⌈x⌉ := by
  rcases le_total d 0 with hd | hd
  · rw [ite_eq_right (Int.ceil_mono (show x + d ≤ x by linarith)).not_gt,
      clip, max_eq_left hd, min_eq_right zero_le_one, add_zero, sub_self]
  rcases le_total 1 d with hu | hu
  · have hh := Int.ceil_mono (show x + 1 ≤ x + d by linarith)
    rw [Int.ceil_add_one] at hh
    rw [ite_eq_left (by omega), clip, max_eq_right hd, min_eq_left hu, Int.ceil_add_one]
    push_cast
    ring
  rw [clip, max_eq_right hd, min_eq_right hu]
  have hl := Int.ceil_mono (show x ≤ x + d by linarith)
  have hh := Int.ceil_mono (show x + d ≤ x + 1 by linarith)
  rw [Int.ceil_add_one] at hh
  split
  · rw [show ⌈x + d⌉ = ⌈x⌉ + 1 by omega]
    push_cast
    ring
  rw [show ⌈x + d⌉ = ⌈x⌉ by omega, sub_self]

/-- Count points whose ceilings change. -/
theorem count (hn : 0 < n) (hm : 0 < m) (x d : ℝ) :
    |(Nat.count (fun i => ⌈grid m n x i⌉ < ⌈grid m n x i + d⌉) n : ℝ) -
      n * clip d| ≤ (m : ℝ) := by
  rw [Nat.count_eq_card_filter_range, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, jump]
  have he (i : ℕ) : grid m n x i + clip d = grid m n (x + clip d) i :=
    add_right_comm _ _ _
  simp only [he]
  exact discrepancy hn hm x (clip_mem d).1

end CeilingGrid
