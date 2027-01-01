/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Stage5
/-! # Stage 5, kernel checks for `31 ≤ t ≤ 42`

One `decide +kernel` per `t`; see `FTQCLean.Quantum.Code.HammingBound.Stage5`. -/

namespace QHBStage5

theorem check_31 : check 31 = true := by decide +kernel
theorem check_32 : check 32 = true := by decide +kernel
theorem check_33 : check 33 = true := by decide +kernel
theorem check_34 : check 34 = true := by decide +kernel
theorem check_35 : check 35 = true := by decide +kernel
theorem check_36 : check 36 = true := by decide +kernel
theorem check_37 : check 37 = true := by decide +kernel
theorem check_38 : check 38 = true := by decide +kernel
theorem check_39 : check 39 = true := by decide +kernel
theorem check_40 : check 40 = true := by decide +kernel
theorem check_41 : check 41 = true := by decide +kernel
theorem check_42 : check 42 = true := by decide +kernel

/-- The kernel check for `31 ≤ t ≤ 42`. -/
theorem check_31_42 : ∀ t, 31 ≤ t → t ≤ 42 → check t = true := by
  intro t h1 h2
  interval_cases t
  exacts [check_31, check_32, check_33, check_34, check_35, check_36, check_37, check_38,
      check_39, check_40, check_41, check_42]

end QHBStage5
