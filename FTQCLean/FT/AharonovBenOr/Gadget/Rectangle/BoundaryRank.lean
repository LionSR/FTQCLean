/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.GuardClock
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A boundary that cannot be skipped

Correctable inputs alone do not determine arbitrary-input behavior.
In particular a full-rank block operator cannot be a clean reset or a
single pair of decoder and outgoing factors when the block has more
than one site.
-/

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

theorem handoff_rank {n : ℕ} {T : Matrix W W ℂ} (h : f.Handoff n T) :
    T.rank ≤ p := by
  obtain ⟨E, L, _, _, rfl⟩ := h
  exact ((Matrix.rank_mul_le_left E L).trans (Matrix.rank_le_card_width E)).trans
    (ZMod.card p).le

theorem uncorrected_identity (h : 1 < Fintype.card I) (n : ℕ) :
    ¬ f.Handoff n (1 : Matrix W W ℂ) := by
  intro he
  have hn := f.handoff_rank he
  rw [Matrix.rank_one, Fintype.card_fun, ZMod.card] at hn
  have hp := (Fact.out : p.Prime).one_lt
  have hh := Nat.pow_lt_pow_right hp h
  rw [pow_one] at hh
  exact (not_lt_of_ge hn) hh

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
