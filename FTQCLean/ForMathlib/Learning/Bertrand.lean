/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith

/-!
# Bertrand price competition

Two firms with the same marginal cost `c` sell a homogeneous good with demand `D`. The firm
quoting the lower price serves the whole market; on a tie the market is split evenly.

* `Bertrand.marginal_cost_nash`: both firms pricing at marginal cost is a Nash equilibrium;
* `Bertrand.nash_iff`: when demand is positive and nonincreasing, it is the *only* pure Nash
  equilibrium — the **Bertrand paradox**: two firms suffice for zero profit.

## References

* J. Bertrand, *Review of Cournot's "Recherches"*, Journal des Savants (1883).
-/

namespace Bertrand

variable (D : ℝ → ℝ) (c : ℝ)

/-- Profit of a firm charging `p` against a rival charging `q`. -/
noncomputable def profit (p q : ℝ) : ℝ :=
  if p < q then (p - c) * D p else if p = q then (p - c) * D p / 2 else 0

/-- `(p₁, p₂)` is a pure Nash equilibrium. -/
def IsNash (p₁ p₂ : ℝ) : Prop :=
  (∀ p, profit D c p p₂ ≤ profit D c p₁ p₂) ∧ ∀ p, profit D c p p₁ ≤ profit D c p₂ p₁

theorem profit_self : profit D c c c = 0 := by simp [profit]

theorem profit_le_zero_of_le {p q : ℝ} (hD : ∀ x, 0 ≤ D x) (hp : p ≤ c) : profit D c p q ≤ 0 := by
  have := hD p
  unfold profit
  split_ifs
  · nlinarith
  · nlinarith
  · exact le_rfl

theorem profit_nonneg_of_ge {p q : ℝ} (hD : ∀ x, 0 ≤ D x) (hp : c ≤ p) : 0 ≤ profit D c p q := by
  have := hD p
  unfold profit
  split_ifs
  · nlinarith
  · nlinarith
  · exact le_rfl

/-- Pricing at marginal cost is a Nash equilibrium. -/
theorem marginal_cost_nash (hD : ∀ x, 0 ≤ D x) : IsNash D c c c := by
  have key : ∀ p, profit D c p c ≤ profit D c c c := fun p => by
    rw [profit_self]
    rcases le_or_gt p c with h | h
    · exact profit_le_zero_of_le D c hD h
    · simp [profit, h.not_gt, h.ne']
  exact ⟨key, key⟩

theorem profit_of_lt {p q : ℝ} (h : p < q) : profit D c p q = (p - c) * D p := by
  simp [profit, h]

theorem profit_of_eq (p : ℝ) : profit D c p p = (p - c) * D p / 2 := by
  simp [profit]

theorem profit_of_gt {p q : ℝ} (h : q < p) : profit D c p q = 0 := by
  simp [profit, h.not_gt, h.ne']

/-- Undercutting a common price above cost is profitable. -/
theorem undercut {p : ℝ} (hD : ∀ x, 0 < D x) (hDa : Antitone D) (hp : c < p) :
    profit D c p p < profit D c ((p + 3 * c) / 4 + (p - c) / 2) p := by
  set p' := (p + 3 * c) / 4 + (p - c) / 2
  have hp' : p' < p := by simp only [p']; linarith
  have h1 : D p ≤ D p' := hDa hp'.le
  have h2 := hD p
  rw [profit_of_eq, profit_of_lt D c hp']
  have : (p - c) * D p / 2 < (p' - c) * D p := by simp only [p']; nlinarith
  have : (p' - c) * D p ≤ (p' - c) * D p' :=
    mul_le_mul_of_nonneg_left h1 (by simp only [p']; linarith)
  linarith

/-- In a Nash equilibrium with `p₁ ≤ p₂`, both prices equal the cost. -/
theorem nash_eq_of_le (hD : ∀ x, 0 < D x) (hDa : Antitone D) {p₁ p₂ : ℝ}
    (h : IsNash D c p₁ p₂) (hle : p₁ ≤ p₂) : p₁ = c ∧ p₂ = c := by
  obtain ⟨h1, h2⟩ := h
  -- firm 1 can always secure `0` by pricing above its rival
  have hn1 : 0 ≤ profit D c p₁ p₂ := by
    have := h1 (p₂ + 1); rwa [profit_of_gt D c (by linarith)] at this
  rcases hle.lt_or_eq with hlt | heq
  · -- strict: firm 2 sells nothing
    have hz2 : profit D c p₂ p₁ = 0 := profit_of_gt D c hlt
    rw [profit_of_lt D c hlt] at hn1 h1
    rcases lt_trichotomy p₁ c with hc | hc | hc
    · -- firm 1 makes a loss
      nlinarith [hD p₁]
    · -- firm 1 can raise its price into `(c, p₂)`
      exfalso
      have hm : (p₁ + p₂) / 2 < p₂ := by linarith
      have := h1 ((p₁ + p₂) / 2)
      rw [profit_of_lt D c hm, hc, sub_self, zero_mul] at this
      have : 0 < ((c + p₂) / 2 - c) * D ((c + p₂) / 2) :=
        mul_pos (by rw [hc] at hlt; linarith) (hD _)
      linarith
    · -- firm 2 can match `p₁`
      exfalso
      have := h2 p₁
      rw [profit_of_eq, hz2] at this
      have : 0 < (p₁ - c) * D p₁ / 2 := half_pos (mul_pos (by linarith) (hD p₁))
      linarith
  · -- equal prices
    subst heq
    rw [profit_of_eq] at hn1
    rcases lt_trichotomy p₁ c with hc | hc | hc
    · nlinarith [hD p₁]
    · exact ⟨hc, hc⟩
    · exact absurd (h1 _) (not_le.2 (undercut D c hD hDa hc))

/-- **The Bertrand paradox.** With positive nonincreasing demand, `(c, c)` is the unique pure
Nash equilibrium. -/
theorem nash_iff (hD : ∀ x, 0 < D x) (hDa : Antitone D) {p₁ p₂ : ℝ} :
    IsNash D c p₁ p₂ ↔ p₁ = c ∧ p₂ = c := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  swap
  · rw [h1, h2]; exact marginal_cost_nash D c fun x => (hD x).le
  rcases le_total p₁ p₂ with hle | hle
  · exact nash_eq_of_le D c hD hDa h hle
  · exact (nash_eq_of_le D c hD hDa ⟨h.2, h.1⟩ hle).symm

end Bertrand
