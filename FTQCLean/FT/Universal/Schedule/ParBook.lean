/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.Universal.JointInput
import FTQCLean.FT.Universal.Schedule.ParMeasure
import FTQCLean.FT.Universal.Schedule.ParTower

/-!
# The threshold rate with wait locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 in the circuit
model of Definition 10.1, with a wait location on every qubit idle at a step (item 3) and the
noise of Definition 10.3 with one rate for preparations, gates, wait locations and measurements;
the proof of Section 14.7.2 with Section 15.5.1 for the wait locations.

The threshold rate `p_T = 1 / (2 C_w)` of the Steane tower with wait locations (`wtower`) and
the constant `C_w = C(1363, 2) · 1836 ^ 2`. Theorem 10.4 itself, for every finite family of
instruments chosen by the records, is `CRec.threshold_instrument`
(`FTQCLean.FT.Universal.Adaptive.InstrumentFinal`).

## Main definitions

* `FProg.wThreshold`: the threshold rate.

## Main statements

* `FProg.wC_eq`, `FProg.wC_mul_le_half`: the constant and `C_w p ≤ 1 / 2` below the threshold.
-/

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

/-- **The threshold rate with wait locations**: `p_T = 1 / (2 C_w)`,
`C_w = C(1363, 2) · 1836 ^ 2`. -/
noncomputable def wThreshold : ℝ := 1 / (2 * (wC : ℝ))

/-- The constant `C_w = C(1363, 2) · 1836 ^ 2 = 3128875779888`. -/
theorem wC_eq : (wC : ℝ) = 3128875779888 := by
  unfold wC
  rw [Nat.choose_two_right]
  norm_num

/-- Below the threshold rate, `C_w p ≤ 1 / 2`. -/
theorem wC_mul_le_half {p : ℝ} (hp : p < wThreshold) : (wC : ℝ) * p ≤ 1 / 2 := by
  unfold wThreshold at hp
  rw [wC_eq] at hp ⊢
  rw [lt_div_iff₀ (by norm_num)] at hp
  linarith

end FProg

end MemTower

end HilbertMB
