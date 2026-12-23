/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Charge

/-!
# The unhalved output error in the SIAM edition

Section 2.6, footnote 3 uses the sum of absolute differences. The
library's statistical distance is half that sum. Halving the requested
accuracy changes the constants of the three resource bounds.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Entrance

def variation [Fintype O] (f g : O → ℝ) : ℝ := ∑ i, |f i - g i|

theorem variation_le [Fintype O] {f g : O → ℝ} (h : statDist f g ≤ ε / 2) :
    variation f g ≤ ε := by
  unfold statDist at h
  unfold variation
  linarith

theorem logSize_half {v : ℕ} (hv : 0 < v) (hp : 0 < ε) :
    logSize v (ε / 2) ≤ 2 * logSize v ε := by
  have hv' : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  let e := min ε (1 / 2)
  have he : 0 < e := by unfold e; positivity
  have he' : e / 2 ≤ min (ε / 2) (1 / 2) := by
    unfold e
    exact le_min (by linarith [min_le_left ε ((1 : ℝ) / 2)])
      (by linarith [min_le_right ε ((1 : ℝ) / 2)])
  have h₂ : Real.log 2 ≤ Real.log (v / e) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by
      unfold e
      linarith [min_le_right ε ((1 : ℝ) / 2)]))
  have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) v)
    (by positivity : 0 < e / 2) he'
  rw [div_div_eq_mul_div, mul_div_right_comm] at h₁
  have hh := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (by norm_num)] at hh
  change _ ≤ 2 * Real.log (v / e)
  unfold logSize
  linarith

def Polylog.increase (C : Polylog) : Polylog :=
  ⟨C.factor * 2 ^ C.degree, C.degree, mul_pos C.pos (by positivity), C.degree_pos⟩

theorem Polylog.half (C : Polylog) {v : ℕ} (hv : 0 < v) (hp : 0 < ε) :
    C.cost v (ε / 2) ≤ C.increase.cost v ε := by
  have hh : 0 ≤ logSize v (ε / 2) := by
    have h := digits_scale hv (show 0 < ε / 2 by positivity)
    linarith [digits_one v (min (ε / 2) 1)]
  change C.factor * logSize v (ε / 2) ^ C.degree ≤
    C.factor * 2 ^ C.degree * logSize v ε ^ C.degree
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (logSize_half hv hp) _) C.pos.le

def Budget.increase (C : Budget) : Budget :=
  ⟨C.space.increase, C.time.increase, C.size.increase⟩

theorem Budget.Holds.half {T : Ports} {V : Alphabet T} {I : Type} {n : ℕ}
    {u : Net G J A B} {z : Net V I C D} {Y : Budget}
    (h : Y.Holds u z n (ε / 2)) (hp : 0 < ε) : Y.increase.Holds u z n ε :=
  ⟨h.space.trans (mul_le_mul_of_nonneg_left (Y.space.half u.events_pos hp) (by positivity)),
    h.time.trans (mul_le_mul_of_nonneg_left (Y.time.half u.events_pos hp) (by positivity)),
    h.size.trans (mul_le_mul_of_nonneg_left (Y.size.half u.events_pos hp) (by positivity))⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
