/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The bisection method

To find a zero of a continuous `f : ℝ → ℝ` with `f a ≤ 0 ≤ f b`, bisection keeps a bracket
`[a_k, b_k]` with a sign change and halves it at every step, keeping the half on which the sign
change persists.

* `Bisection.sign_inv`: the invariant `f a_k ≤ 0 ≤ f b_k`.
* `Bisection.width`: `b_k - a_k = (b - a) / 2^k`.
* `Bisection.exists_root_mem`: every bracket contains a zero of `f` (intermediate value theorem),
  so the midpoint is within `(b - a) / 2^(k+1)` of a zero (`Bisection.mid_close`).
* `Bisection.tendsto_root`: the left endpoints converge, and their limit is a zero of `f`.

## References

* R. L. Burden, J. D. Faires, *Numerical Analysis*, 9th ed., Brooks/Cole (2010), §2.1.
-/

open Filter Topology

namespace Bisection

variable (f : ℝ → ℝ)

/-- One bisection step on a bracket. -/
noncomputable def step (I : ℝ × ℝ) : ℝ × ℝ :=
  if f ((I.1 + I.2) / 2) ≤ 0 then ((I.1 + I.2) / 2, I.2) else (I.1, (I.1 + I.2) / 2)

/-- The brackets. -/
noncomputable def br (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => step f (br a b k)

variable {f} {a b : ℝ}

theorem sign_inv (ha : f a ≤ 0) (hb : 0 ≤ f b) (k : ℕ) :
    f (br f a b k).1 ≤ 0 ∧ 0 ≤ f (br f a b k).2 := by
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
    simp only [br, step]
    split_ifs with h
    · exact ⟨h, ih.2⟩
    · exact ⟨ih.1, (not_le.1 h).le⟩

theorem width (k : ℕ) : (br f a b k).2 - (br f a b k).1 = (b - a) / 2 ^ k := by
  induction k with
  | zero => simp [br]
  | succ k ih =>
    simp only [br, step]
    split_ifs <;> · simp only; rw [pow_succ, ← div_div, ← ih]; ring

theorem le_of_le (hab : a ≤ b) (k : ℕ) : (br f a b k).1 ≤ (br f a b k).2 := by
  have := width (f := f) (a := a) (b := b) k
  have : 0 ≤ (b - a) / 2 ^ k := div_nonneg (by linarith) (by positivity)
  linarith

theorem fst_mono (hab : a ≤ b) : Monotone fun k => (br f a b k).1 := by
  refine monotone_nat_of_le_succ fun k => ?_
  have := le_of_le (f := f) hab k
  simp only [br, step]
  split_ifs <;> simp only <;> linarith

theorem snd_anti (hab : a ≤ b) : Antitone fun k => (br f a b k).2 := by
  refine antitone_nat_of_succ_le fun k => ?_
  have := le_of_le (f := f) hab k
  simp only [br, step]
  split_ifs <;> simp only <;> linarith

/-- **Every bracket contains a zero.** -/
theorem exists_root_mem (hf : Continuous f) (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b)
    (k : ℕ) : ∃ r, (br f a b k).1 ≤ r ∧ r ≤ (br f a b k).2 ∧ f r = 0 := by
  obtain ⟨h1, h2⟩ := sign_inv (b := b) ha hb k
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc (le_of_le hab k) hf.continuousOn
    ⟨h1, h2⟩
  exact ⟨r, hr1, hr2, hr⟩

/-- **Error bound**: the midpoint of the `k`-th bracket is within `(b - a) / 2^(k+1)` of a
zero of `f`. -/
theorem mid_close (hf : Continuous f) (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b) (k : ℕ) :
    ∃ r, f r = 0 ∧ |((br f a b k).1 + (br f a b k).2) / 2 - r| ≤ (b - a) / 2 ^ (k + 1) := by
  obtain ⟨r, h1, h2, hr⟩ := exists_root_mem hf hab ha hb k
  refine ⟨r, hr, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  · have := width (f := f) (a := a) (b := b) k
    rw [pow_succ, ← div_div]
    linarith

/-- **The left endpoints converge to a zero of `f`.** -/
theorem tendsto_root (hf : Continuous f) (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ r, f r = 0 ∧ Tendsto (fun k => (br f a b k).1) atTop (𝓝 r) := by
  have hbdd : BddAbove (Set.range fun k => (br f a b k).1) :=
    ⟨b, by
      rintro _ ⟨k, rfl⟩
      exact (le_of_le hab k).trans (snd_anti (f := f) hab (Nat.zero_le k))⟩
  set r := ⨆ k, (br f a b k).1
  have hlim : Tendsto (fun k => (br f a b k).1) atTop (𝓝 r) :=
    tendsto_atTop_ciSup (fst_mono hab) hbdd
  have hw : Tendsto (fun k : ℕ => (b - a) / 2 ^ k) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv, ← inv_pow]
    rw [show (0 : ℝ) = (b - a) * 0 by ring]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  have hlim2 : Tendsto (fun k => (br f a b k).2) atTop (𝓝 r) := by
    have : (fun k => (br f a b k).2) = fun k => (br f a b k).1 + (b - a) / 2 ^ k := by
      funext k; have := width (f := f) (a := a) (b := b) k; linarith
    rw [this, show r = r + 0 by ring]
    exact hlim.add hw
  refine ⟨r, le_antisymm ?_ ?_, hlim⟩
  · exact le_of_tendsto ((hf.tendsto r).comp hlim)
      (Eventually.of_forall fun k => (sign_inv ha hb k).1)
  · exact ge_of_tendsto ((hf.tendsto r).comp hlim2)
      (Eventually.of_forall fun k => (sign_inv ha hb k).2)

end Bisection
