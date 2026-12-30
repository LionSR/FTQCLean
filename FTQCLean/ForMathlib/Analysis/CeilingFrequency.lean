/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.CeilingGrid
import FTQCLean.ForMathlib.Analysis.SquareFrequency

/-!
# Limiting frequency of jumps at a moving ceiling

Between consecutive squares let the argument of a ceiling
advance by `m` units, up to a perturbation tending to zero.
The initial phase may change arbitrarily between intervals.
Counting jumps for a displacement `d` gives density `clip d`.
-/

open Filter Topology Real

namespace CeilingGrid

/-- Use a possibly different intercept on each square interval. -/
noncomputable def walk (m : ℕ) (c : ℕ → ℝ) (k : ℕ) :=
  grid m (2 * k.sqrt) (c k.sqrt) (k - k.sqrt ^ 2)

/-- The error from this piecewise affine sequence tends to zero. -/
def Approx (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto (fun k => f k - walk m c k) atTop (𝓝 0)

/-- A change of one or more whole units. -/
def Jump (f : ℕ → ℝ) (a b : ℝ) (k : ℕ) := ⌈f k - b⌉ < ⌈f k - a⌉

variable {m t : ℕ} {f j : ℕ → ℝ} {a b ε : ℝ}

open Classical in
private theorem block (hm : 0 < m) (ht : 0 < t) (c : ℕ → ℝ) (a b : ℝ) :
    |(Nat.count (fun i => Jump (walk m c) a b (t ^ 2 + i)) (2 * t + 1) : ℝ) -
      clip (b - a) * (2 * t + 1)| ≤ m + 1 := by
  have he : Nat.count (fun i => Jump (walk m c) a b (t ^ 2 + i)) (2 * t) =
      Nat.count (fun i => ⌈grid m (2 * t) (c t - b) i⌉ <
        ⌈grid m (2 * t) (c t - b) i + (b - a)⌉) (2 * t) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    have ht' : (t ^ 2 + i).sqrt = t := by
      rw [sq]
      exact Nat.sqrt_add_eq _ (by have := Finset.mem_range.mp hi; omega)
    rw [Jump, walk, ht', Nat.add_sub_cancel_left]
    have hb : grid m (2 * t) (c t) i - b = grid m (2 * t) (c t - b) i := by unfold grid; ring
    have ha : grid m (2 * t) (c t) i - a = grid m (2 * t) (c t - b) i + (b - a) := by
      unfold grid
      ring
    rw [ha, hb]
  have hh := count (by omega : 0 < 2 * t) hm (c t - b) (b - a)
  rw [← he, abs_le] at hh
  rw [Nat.count_succ, Nat.cast_add, abs_le]
  push_cast at hh
  split <;> push_cast <;> constructor <;>
    linarith only [hh, (clip_mem (b - a)).1, (clip_mem (b - a)).2]

open Classical in
theorem walk_density (hm : 0 < m) (c : ℕ → ℝ) (a b : ℝ) :
    Tendsto (fun n => (Nat.count (Jump (walk m c) a b) n : ℝ) / n)
      atTop (𝓝 (clip (b - a))) :=
  SquareFrequency.density (M := 1) (clip_mem _).1 (clip_mem _).2 (Nat.cast_nonneg m)
    fun _ ht => block hm ht c a b

theorem Jump.transfer {a' b' : ℝ} (h : Tendsto (fun k => f k - j k) atTop (𝓝 0)) (he : 0 < ε)
    (ha : a' ≤ a - ε) (hb : b + ε ≤ b') :
    ∀ᶠ k in atTop, Jump f a b k → Jump j a' b' k := by
  filter_upwards [h.eventually_const_lt (neg_lt_zero.mpr he), h.eventually (gt_mem_nhds he)]
    with k hl hu
  intro hj
  exact lt_of_le_of_lt (Int.ceil_mono (by linarith only [hu, hl, hb] : j k - b' ≤ f k - b))
    (lt_of_lt_of_le hj (Int.ceil_mono (by linarith only [hu, hl, ha] : f k - a ≤ j k - a')))

open Classical in
/-- The gap may straddle an integer, even if the first point
of each grid happens to be an integer. -/
theorem Approx.density (h : Approx f m) (hm : 0 < m) (a b : ℝ) :
    Tendsto (fun n => (Nat.count (Jump f a b) n : ℝ) / n) atTop (𝓝 (clip (b - a))) := by
  obtain ⟨c, hc⟩ := h
  apply tendsto_order.mpr
  constructor
  · intro y hy
    let ε := (clip (b - a) - y) / 3
    have he : 0 < ε := by unfold ε; linarith
    have hc' : Tendsto (fun k => walk m c k - f k) atTop (𝓝 0) := by
      simpa only [neg_zero, neg_sub] using hc.neg
    apply SquareFrequency.eventual_lower (Jump.transfer hc' he (by linarith) (by linarith))
      (walk_density hm c (a + ε) (b - ε))
    have hl := clip_le_add (by positivity : 0 ≤ 2 * ε)
      (by linarith : b - a ≤ (b - ε - (a + ε)) + 2 * ε)
    unfold ε at *
    linarith
  intro y hy
  let ε := (y - clip (b - a)) / 3
  have he : 0 < ε := by unfold ε; linarith
  apply SquareFrequency.eventual_upper (Jump.transfer hc he le_rfl le_rfl)
    (walk_density hm c (a - ε) (b + ε))
  have hl := clip_le_add (by positivity : 0 ≤ 2 * ε)
    (by linarith : b + ε - (a - ε) ≤ b - a + 2 * ε)
  unfold ε at *
  linarith

end CeilingGrid
