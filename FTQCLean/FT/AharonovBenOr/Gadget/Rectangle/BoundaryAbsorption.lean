/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.GuardedSUM

/-!
# Keeping the undamaged input when its neighbor is arbitrary

These are rectangular-matrix statements. The defective port can be
entangled with the good port or the reference, and has its entire
physical dimension as input. Its local operator is absorbed before
the intended SUM. There is no extra paid occurrence on either port.
-/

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

def pack {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ) : Matrix Pair (X × Y) ℂ :=
  Matrix.of fun w x => A (fun i => w (none, i)) x.1 * B (fun i => w (some (), i)) x.2

theorem input_pack {X Y : Type} (L R : Rows) (A : Matrix W X ℂ) (B : Matrix W Y ℂ) :
    inputPair L R * pack A B = (L * A) ⊗ₖ (R * B) := by
  rw [Matrix.mul_kronecker_mul]
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp wireWordsEquiv]
  rfl

variable {n : ℕ} {T : Matrix (WordPair I p) (WordPair I p) ℂ}

theorem keep_control (h : f.SumHandoff n T) {E : Op} (he : E ∈ f.sector f.budget) :
    ∃ (Y : Cols) (A : Rows), Y ∈ f.pairSector n ∧
      T * pack E (1 : Matrix W W ℂ) = Y * logicalSUM p * ((1 : Matrix Q Q ℂ) ⊗ₖ A) := by
  obtain ⟨L, R, Y, hl, _, hy, rfl⟩ := h
  obtain ⟨c, hc⟩ := hl E he
  refine ⟨Y, c • R, hy, ?_⟩
  rw [Matrix.mul_assoc, input_pack, hc, Matrix.mul_one,
    Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem keep_target (h : f.SumHandoff n T) {E : Op} (he : E ∈ f.sector f.budget) :
    ∃ (Y : Cols) (A : Rows), Y ∈ f.pairSector n ∧
      T * pack (1 : Matrix W W ℂ) E = Y * logicalSUM p * (A ⊗ₖ (1 : Matrix Q Q ℂ)) := by
  obtain ⟨L, R, Y, _, hr, hy, rfl⟩ := h
  obtain ⟨c, hc⟩ := hr E he
  refine ⟨Y, c • L, hy, ?_⟩
  rw [Matrix.mul_assoc, input_pack, hc, Matrix.mul_one,
    Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem read_pair {L R : Rows} (hl : f.Reads L) (hr : f.Reads R)
    {E : Cols} (he : E ∈ f.pairSector n) (hn : n ≤ f.budget) :
    ∃ c : ℂ, inputPair L R * E = c • (1 : Gate) := by
  let S := Submodule.span ℂ ({1} : Set Gate)
  have h : f.pairSector n ≤ S.comap (post (inputPair L R)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, ha, B, hb, rfl⟩
    obtain ⟨a, h₁⟩ := hl A (f.sector_mono hn ha)
    obtain ⟨b, h₂⟩ := hr B (f.sector_mono hn hb)
    change inputPair L R * pack A B ∈ S
    rw [input_pack, h₁, h₂, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
    exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show inputPair L R * E ∈ S from h he)
  exact ⟨c, hc.symm⟩

theorem keep_both (h : f.SumHandoff n T) {E : Cols} {m : ℕ}
    (he : E ∈ f.pairSector m) (hm : m ≤ f.budget) :
    ∃ Y ∈ f.pairSector n, T * E = Y * logicalSUM p := by
  obtain ⟨L, R, Y, hl, hr, hy, rfl⟩ := h
  obtain ⟨c, hc⟩ := f.read_pair hl hr he hm
  refine ⟨c • Y, Submodule.smul_mem _ _ hy, ?_⟩
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem pair_encoder_mem (n : ℕ) : outputPair f.encodeWord f.encodeWord ∈ f.pairSector n :=
  Submodule.subset_span ⟨_, f.encoder_mem n, _, f.encoder_mem n, rfl⟩

theorem pair_sector_mono {a b : ℕ} (h : a ≤ b) : f.pairSector a ≤ f.pairSector b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, hl, R, hr, rfl⟩
  exact Submodule.subset_span ⟨_, f.sector_mono h hl, _, f.sector_mono h hr, rfl⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
