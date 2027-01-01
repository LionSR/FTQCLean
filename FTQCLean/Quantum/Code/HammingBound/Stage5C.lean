/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Stage5
/-! # Stage 5, kernel checks for `52 ≤ t ≤ 59`

One `decide +kernel` per `t`; see `FTQCLean.Quantum.Code.HammingBound.Stage5`. -/

namespace QHBStage5

theorem check_52 : check 52 = true := by decide +kernel
theorem check_53 : check 53 = true := by decide +kernel
theorem check_54 : check 54 = true := by decide +kernel
theorem check_55 : check 55 = true := by decide +kernel
theorem check_56 : check 56 = true := by decide +kernel
theorem check_57 : check 57 = true := by decide +kernel
theorem check_58 : check 58 = true := by decide +kernel
theorem check_59 : check 59 = true := by decide +kernel

/-- The kernel check for `52 ≤ t ≤ 59`. -/
theorem check_52_59 : ∀ t, 52 ≤ t → t ≤ 59 → check t = true := by
  intro t h1 h2
  interval_cases t
  exacts [check_52, check_53, check_54, check_55, check_56, check_57, check_58, check_59]

end QHBStage5
