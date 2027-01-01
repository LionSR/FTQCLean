/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MagicCheck.FlaggedCertificate

/-! # Pairs of faults, rows 0 to 180 (see `FlaggedPairs`) -/

namespace FlaggedCertificate

-- The kernel checks below run one after another, to bound the memory.
set_option Elab.async false

theorem rows0 : rows 0 34 = true := by decide +kernel
theorem rows1 : rows 34 34 = true := by decide +kernel
theorem rows2 : rows 68 36 = true := by decide +kernel
theorem rows3 : rows 104 38 = true := by decide +kernel
theorem rows4 : rows 142 39 = true := by decide +kernel

end FlaggedCertificate
