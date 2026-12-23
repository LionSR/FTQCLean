/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.FlaggedHistories

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM.Regression

open NativeFlaggedPattern NativeSUMRawAlphabet TwoBlockSumBoundary
open NativeCleanStack

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {o₀ o₁ : List I}
  {K₀ : SUMClock I p o₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p o₁ → Type} [∀ i, Fintype (K₁ i)]

variable (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
  (a : SUMClock I p o₀ → Bool) (b : SUMClock I p o₁ → Bool)

example : ∑ h, (F.rawPair a b h)ᴴ * F.rawPair a b h = 1 := F.rawPair_complete a b

example (h : RawHistory K₀) :
    ∑ v, (rawOperator (F.next h) b v)ᴴ * rawOperator (F.next h) b v = 1 :=
  (F.slots_complete a b).2 h

example (h : (F.firstPattern a).Outcome) (v : (F.nextPattern a b h).Outcome) :
    F.rawPair a b (F.pairEmbedding a b ⟨h,v⟩) =
      sequentialSUMOperator (F.firstPattern a) (F.nextPattern a b) ⟨h,v⟩ := by
  rw [F.rawPair_eq_pad, pad_hit]

example (u : RawHistory K₀) (v : RawHistory K₁) (hu :
    u ∉ Set.range (rawHistory F.first a)) : F.rawPair a b (u,v) = 0 := by
  unfold FeedbackPlan.rawPair rawOperator
  rw [chronological_zero_off_rawHistory F.first a u hu, Matrix.mul_zero]

end FTQCLean.AharonovBenOr.NativeFlaggedSUM.Regression
