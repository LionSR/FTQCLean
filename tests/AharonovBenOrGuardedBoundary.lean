/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.BoundaryRank
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeExamples

/-! # Arbitrary incoming blocks in the noisy polynomial SUM -/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
  {w : Waits I p} {A : Type} [DecidableEq A] (c : f.GuardClock (withTurns w) ↪ A)
  (F : Finset A) (d e : f.NativeStation (withTurns w))

example : (f.protectedSUM hp c F d e).IsTP :=
  f.protectedSUM_tp hp c F d e

include hk in
example (h : (hits c F).card ≤ 1) (l : (f.protectedSUM hp c F d e).Index) :
    ∃ (Y : Cols) (L : Rows), Y ∈ f.pairSector (hits c F).card ∧
      (f.protectedSUM hp c F d e).op l * pack f.encodeWord (1 : Matrix W W ℂ) =
        Y * logicalSUM p * ((1 : Matrix Q Q ℂ) ⊗ₖ L) :=
  f.keep_control (f.protectedSUM_handoff hp c F d e hk h l) (f.encoder_mem _)

include hk in
example (h : (hits c F).card ≤ 1) (l : (f.protectedSUM hp c F d e).Index)
    (E : Op) (he : E ∈ f.sector f.budget) :
    ∃ (Y : Cols) (L : Rows), Y ∈ f.pairSector (hits c F).card ∧
      (f.protectedSUM hp c F d e).op l * pack (1 : Matrix W W ℂ) E =
        Y * logicalSUM p * (L ⊗ₖ (1 : Matrix Q Q ℂ)) :=
  f.keep_target (f.protectedSUM_handoff hp c F d e hk h l) he

open Thirteen

attribute [local instance] Thirteen.prime

example (n : ℕ) : ¬ frame.Handoff n (1 : Matrix (Fin 13 → ZMod 17) (Fin 13 → ZMod 17) ℂ) :=
  frame.uncorrected_identity (by simp) n

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
