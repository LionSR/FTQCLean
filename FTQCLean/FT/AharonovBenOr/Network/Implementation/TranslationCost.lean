/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.SourcePrecision

/-!
# Resource accounting for two finite compilers and the recursion
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

theorem logTarget_mono {u v : ℕ} (h : u ≤ v) (hε : 0 < ε) :
    logTarget u ε ≤ logTarget v ε := by
  unfold logTarget
  apply max_le_max le_rfl
  rw [div_eq_mul_inv, div_eq_mul_inv (Real.log _)]
  apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr (Real.log_nonpos (by norm_num) (by norm_num)))
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left hε.le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))

theorem allowance_mono {u v a b n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) (hε : 0 < ε)
    (h : u ≤ v) (hab : a ≤ b) :
    allowance k u ε a n ≤ allowance k v ε b n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  have hl : 0 ≤ logTarget u ε := zero_le_one.trans (logTarget_ge _ _)
  unfold allowance
  refine mul_le_mul (Nat.cast_le.mpr hab) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl (logTarget_mono h hε) (Real.logb_nonneg hk' hn'))
      (sq_nonneg _)

theorem scaled_cost {a b v u x y n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) (hε : 0 < ε)
    (hv : u ≤ v) (hab : a ≤ b) (h : (x : ℝ) ≤ allowance k u ε a n)
    {d : ℕ} (hy : y ≤ x * d) : (y : ℝ) ≤ allowance k v ε b n * d := by
  refine (Nat.cast_le.mpr hy).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (allowance_mono hk hn hε hv hab)) (by positivity)

/-- Explicit bounds in source units, including both changes of library.
The first and last triples give the two compiler costs. -/
structure Net.TranslationCost {I : Type} [Fintype I] (z : Net H I C D)
    (u : Net K J A B) (s₀ t₀ w₀ s₁ t₁ w₁ m t w k : ℕ) (ε : ℝ) : Prop where
  once : z.Numbered
  timed : z.Timed
  volume : (z.events.length : ℝ) ≤
    allowance k (u.events.length * s₀) ε (u.events.length * s₀) m * s₁
  time : (z.ticks : ℝ) ≤ allowance k (u.events.length * s₀) ε (u.ticks * t₀) t * t₁
  space : (z.space : ℝ) ≤ allowance k (u.events.length * s₀) ε (u.space * w₀) w * w₁

end

end FTQCLean.AharonovBenOr.LevelReduction
