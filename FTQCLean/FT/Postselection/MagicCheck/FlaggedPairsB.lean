/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MagicCheck.FlaggedPairsA

/-! # Pairs of faults, rows 181 to 424 (see `FlaggedPairs`) -/

namespace FlaggedCertificate

-- The kernel checks below run one after another, to bound the memory.
set_option Elab.async false

theorem rows5 : rows 181 42 = true := by decide +kernel
theorem rows6 : rows 223 44 = true := by decide +kernel
theorem rows7 : rows 267 48 = true := by decide +kernel
theorem rows8 : rows 315 52 = true := by decide +kernel
theorem rows9 : rows 367 58 = true := by decide +kernel

end FlaggedCertificate
