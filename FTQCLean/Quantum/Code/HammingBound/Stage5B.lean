/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Stage5
/-! # Stage 5, kernel checks for `43 ≤ t ≤ 51`

One `decide +kernel` per `t`; see `FTQCLean.Quantum.Code.HammingBound.Stage5`. -/

namespace QHBStage5

theorem check_43 : check 43 = true := by decide +kernel
theorem check_44 : check 44 = true := by decide +kernel
theorem check_45 : check 45 = true := by decide +kernel
theorem check_46 : check 46 = true := by decide +kernel
theorem check_47 : check 47 = true := by decide +kernel
theorem check_48 : check 48 = true := by decide +kernel
theorem check_49 : check 49 = true := by decide +kernel
theorem check_50 : check 50 = true := by decide +kernel
theorem check_51 : check 51 = true := by decide +kernel

/-- The kernel check for `43 ≤ t ≤ 51`. -/
theorem check_43_51 : ∀ t, 43 ≤ t → t ≤ 51 → check t = true := by
  intro t h1 h2
  interval_cases t
  exacts [check_43, check_44, check_45, check_46, check_47, check_48, check_49, check_50,
      check_51]

end QHBStage5
