/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Monotone.Basic

/-!
# Interval-reduction search for unimodal functions: ternary and golden-section search

Let `f : ℝ → ℝ` be strictly unimodal on `[a, b]` with mode `m`: strictly decreasing on
`[a, m]` and strictly increasing on `[m, b]`. For `ρ ∈ [0, 1/2]` one step of interval reduction
evaluates `f` at `c = a + ρ(b - a)` and `d = b - ρ(b - a)`, and keeps `[a, d]` if
`f c ≤ f d`, and `[c, b]` otherwise.

* `GoldenSection.mode_mem`: the mode stays in every bracket.
* `GoldenSection.width`: the bracket width is `(1 - ρ)^k (b - a)`, so
  `GoldenSection.dist_mode_le`: `|a_k - m| ≤ (1 - ρ)^k (b - a)`. (`ρ = 1/3` is ternary search.)
* `GoldenSection.golden_sq`: the golden ratio `ρ = (3 - √5)/2` satisfies `ρ = (1 - ρ)²`, and
  `GoldenSection.reuse_left`, `GoldenSection.reuse_right`: with this `ρ` one of the two new probe
  points coincides with an old one, so each step costs a single function evaluation; the width
  shrinks by `1 - ρ = (√5 - 1)/2 ≈ 0.618` per evaluation.

## References

* J. Kiefer, *Sequential minimax search for a maximum*, Proc. AMS 4 (1953).
-/

namespace GoldenSection

variable (ρ : ℝ) (f : ℝ → ℝ)

/-- One interval-reduction step. -/
noncomputable def step (I : ℝ × ℝ) : ℝ × ℝ :=
  if f (I.1 + ρ * (I.2 - I.1)) ≤ f (I.2 - ρ * (I.2 - I.1)) then (I.1, I.2 - ρ * (I.2 - I.1))
  else (I.1 + ρ * (I.2 - I.1), I.2)

/-- The brackets. -/
noncomputable def br (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => step ρ f (br a b k)

variable {ρ f} {a b : ℝ}

theorem width (k : ℕ) : (br ρ f a b k).2 - (br ρ f a b k).1 = (1 - ρ) ^ k * (b - a) := by
  induction k with
  | zero => simp [br]
  | succ k ih =>
    simp only [br, step]
    split_ifs <;> · simp only; rw [pow_succ, mul_comm _ (1 - ρ), mul_assoc, ← ih]; ring

/-- One step keeps the mode in the bracket. -/
theorem step_mem (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) {m u v : ℝ}
    (hdec : StrictAntiOn f (Set.Icc a m)) (hinc : StrictMonoOn f (Set.Icc m b))
    (h1 : a ≤ u) (h2 : u ≤ m) (h3 : m ≤ v) (h4 : v ≤ b) :
    a ≤ (step ρ f (u, v)).1 ∧ (step ρ f (u, v)).1 ≤ m ∧ m ≤ (step ρ f (u, v)).2 ∧
      (step ρ f (u, v)).2 ≤ b := by
  have hw : 0 ≤ v - u := by linarith
  have hc : u ≤ u + ρ * (v - u) := by nlinarith
  have hcd : u + ρ * (v - u) ≤ v - ρ * (v - u) := by nlinarith
  have hd : v - ρ * (v - u) ≤ v := by nlinarith
  unfold step
  split_ifs with h
  · refine ⟨h1, h2, ?_, by linarith⟩
    by_contra hlt
    push Not at hlt
    rcases lt_or_eq_of_le hcd with hlt' | heq
    · -- both probes lie left of the mode, where `f` is strictly decreasing
      have := hdec ⟨by linarith, by linarith⟩ ⟨by linarith, hlt.le⟩ hlt'
      linarith
    · -- `c = d` forces a degenerate bracket `u = v`, so `d = v ≥ m`
      have : (1 - 2 * ρ) * (v - u) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · linarith
  · push Not at h
    refine ⟨by linarith, ?_, h3, h4⟩
    by_contra hlt
    push Not at hlt
    have hcd' : u + ρ * (v - u) < v - ρ * (v - u) := by
      rcases lt_or_eq_of_le hcd with h' | h'
      · exact h'
      · rw [h'] at h; exact absurd h (lt_irrefl _)
    have := hinc ⟨hlt.le, by linarith⟩ ⟨by linarith, by linarith⟩ hcd'
    linarith

/-- **The mode stays in the bracket.** -/
theorem mode_mem (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hdec : StrictAntiOn f (Set.Icc a m)) (hinc : StrictMonoOn f (Set.Icc m b)) (k : ℕ) :
    a ≤ (br ρ f a b k).1 ∧ (br ρ f a b k).1 ≤ m ∧ m ≤ (br ρ f a b k).2 ∧
      (br ρ f a b k).2 ≤ b := by
  induction k with
  | zero => exact ⟨le_rfl, ham, hmb, le_rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    exact step_mem hρ0 hρ hdec hinc h1 h2 h3 h4

/-- **Convergence rate.** -/
theorem dist_mode_le (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hdec : StrictAntiOn f (Set.Icc a m)) (hinc : StrictMonoOn f (Set.Icc m b)) (k : ℕ) :
    |(br ρ f a b k).1 - m| ≤ (1 - ρ) ^ k * (b - a) := by
  obtain ⟨_, h2, h3, _⟩ := mode_mem hρ0 hρ ham hmb hdec hinc k
  have := width (ρ := ρ) (f := f) (a := a) (b := b) k
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- The golden-section parameter. -/
noncomputable def ρg : ℝ := (3 - Real.sqrt 5) / 2

theorem golden_sq : ρg = (1 - ρg) ^ 2 := by
  unfold ρg
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith

theorem ρg_pos : 0 < ρg := by
  unfold ρg
  have : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem ρg_lt : ρg < 1 / 2 := by
  unfold ρg
  have : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Point reuse, left case**: after keeping `[u, d]`, the new right probe is the old `c`. -/
theorem reuse_left (u v : ℝ) :
    (v - ρg * (v - u)) - ρg * ((v - ρg * (v - u)) - u) = u + ρg * (v - u) := by
  have h := golden_sq
  have : ρg * (v - u) = (1 - ρg) ^ 2 * (v - u) := by rw [← h]
  linear_combination (-1 : ℝ) * this

/-- **Point reuse, right case**: after keeping `[c, v]`, the new left probe is the old `d`. -/
theorem reuse_right (u v : ℝ) :
    (u + ρg * (v - u)) + ρg * (v - (u + ρg * (v - u))) = v - ρg * (v - u) := by
  have h := golden_sq
  have : ρg * (v - u) = (1 - ρg) ^ 2 * (v - u) := by rw [← h]
  linear_combination this

end GoldenSection
