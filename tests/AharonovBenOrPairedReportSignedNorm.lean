/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.ReportSignedNorm

/-! Native regression: the clean reader has no signed deviation on any input. -/

open Finset Matrix FTQCLean.TerminalReportNorm
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open scoped BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

example (α : U) (d : ℕ) (raw : W) :
    wrongMass (reportedPairLabel α d) (reportedPairLabel α d)
      (cleanPairReport (I := I) (p := p)).weight raw = 0 := by
  apply sum_eq_zero
  intro report _
  by_cases h : report = raw
  · subst report
    simp
  · simp [cleanPairReport, Ne.symm h]

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

example {n : ℕ} {S : Type} [Fintype S] (α : RepeatedExtraction.Word I p) (d : ℕ)
    (w : (Fin n × S) × WordPair I p → ℂ) :
    (∑ q, traceNorm (decodedReferenceBlock α d
      (cleanPairReport (I := I) (p := p)) w q -
        decodedReferenceBlock α d (cleanPairReport (I := I) (p := p)) w q)) = 0 := by
  simp only [sub_self, traceNorm_zero, sum_const_zero]

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
