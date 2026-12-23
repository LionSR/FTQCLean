/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-!
# Hotelling's location game

Two firms choose locations `a, b ∈ [0, 1]` on a street; consumers are uniform on `[0, 1]` and
buy from the nearer firm (splitting evenly on ties). Firm `1`'s market share is
`(a + b) / 2` if `a < b`, `1 - (a + b) / 2` if `a > b`, and `1 / 2` if `a = b`.

* `Hotelling.isNE_half`: both firms locating at the centre is a Nash equilibrium;
* `Hotelling.eq_half_of_isNE`: it is the only one — **the principle of minimum
  differentiation** (Hotelling 1929), the game-theoretic core of the median voter theorem.
-/

namespace Hotelling

/-- Market share of a firm at `a` against a rival at `b`. -/
noncomputable def share (a b : ℝ) : ℝ :=
  if a < b then (a + b) / 2 else if b < a then 1 - (a + b) / 2 else 1 / 2

/-- A pure Nash equilibrium of the location game on `[0, 1]`. -/
def IsNE (a b : ℝ) : Prop :=
  (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1) ∧
    (∀ x, 0 ≤ x → x ≤ 1 → share x b ≤ share a b) ∧ ∀ y, 0 ≤ y → y ≤ 1 → share y a ≤ share b a

theorem share_self (a : ℝ) : share a a = 1 / 2 := by simp [share]

/-- Against a rival at the centre, every location earns at most `1 / 2`. -/
theorem share_le_half (x : ℝ) : share x (1 / 2) ≤ 1 / 2 := by
  unfold share
  split_ifs <;> linarith

theorem isNE_half : IsNE (1 / 2) (1 / 2) :=
  ⟨by norm_num, fun x _ _ => by rw [share_self]; exact share_le_half x,
    fun y _ _ => by rw [share_self]; exact share_le_half y⟩

/-- Distinct locations are not an equilibrium: the firm on the left gains by moving right
towards its rival. -/
theorem not_isNE_of_lt {a b : ℝ} (hab : a < b) : ¬ IsNE a b := by
  rintro ⟨⟨ha0, -, -, hb1⟩, h1, -⟩
  have := h1 ((a + b) / 2) (by linarith) (by linarith)
  have hlt : (a + b) / 2 < b := by linarith
  unfold share at this
  simp only [hab, hlt, ↓reduceIte] at this
  linarith

/-- **Minimum differentiation**: the unique equilibrium is both firms at the centre. -/
theorem eq_half_of_isNE {a b : ℝ} (h : IsNE a b) : a = 1 / 2 ∧ b = 1 / 2 := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd h (not_isNE_of_lt hlt)
    · exact heq
    · exact absurd ⟨⟨h.1.2.2.1, h.1.2.2.2, h.1.1, h.1.2.1⟩, h.2.2, h.2.1⟩ (not_isNE_of_lt hgt)
  subst hab
  obtain ⟨-, h1, -⟩ := h
  have := h1 (1 / 2) (by norm_num) (by norm_num)
  rw [share_self] at this
  unfold share at this
  split_ifs at this with h2 h3
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith

end Hotelling
