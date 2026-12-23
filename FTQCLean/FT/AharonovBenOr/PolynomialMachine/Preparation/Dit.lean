/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Syndrome

/-!
# Syndrome records for a translated input

The unaffected amplitude can have arbitrary logical or reference
indices. Each possible record preserves those amplitudes with a
common scalar. An impossible record gives the zero matrix.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

def SupportedRows (C : LinearCode κ I) (U : Matrix Wd J ℂ) : Prop :=
  ∀ x, x ∉ C → ∀ j, U x j = 0

def translated (e : Wd) (U : Matrix Wd J ℂ) : Matrix Wd J ℂ :=
  Matrix.of fun x j => U (x - e) j

variable {C : LinearCode (ZMod p) I} {U : Matrix (I → ZMod p) J ℂ}
    {k : ℕ} {e r : I → ZMod p}

theorem no_syndrome (hu : SupportedRows C U) (hr : r - e ∉ C) :
    rows (checkInput C (translated e U)) r = 0 := by
  classical
  ext x j
  rw [check_entry]
  by_cases hx : x - e ∈ C
  · have h : r - x ∉ C.toAddSubgroup := by
      intro h
      apply hr
      simpa using C.add_mem (show r - x ∈ C from h) hx
    rw [syndromeTarget, ite_eq_right h, mul_zero]
    rfl
  rw [translated, Matrix.of_apply, hu _ hx, zero_mul]
  rfl

theorem syndrome_record (hu : SupportedRows C U) (hr : r - e ∈ C)
    (hl : correctionLeader C r = e) :
    decided (correctionDecision C) r * rows (checkInput C (translated e U)) r =
      syndromeAmplitude C.toAddSubgroup • U := by
  classical
  ext x j
  rw [decision_entry, check_entry, hl, translated, Matrix.of_apply, add_sub_cancel_right,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ C
  · have h : r - (x + e) ∈ C.toAddSubgroup := by
      rw [show r - (x + e) = r - e - x by abel]
      exact C.sub_mem hr hx
    rw [syndromeTarget, ite_eq_left h, mul_comm]
  rw [hu _ hx, zero_mul, mul_zero]

theorem syndrome_effective (hu : SupportedRows C U) (he : hammingNorm e ≤ k)
    (hd : ((2 * (2 * k) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Wd)) :
    Effective (correctionDecision C) k (checkInput C (translated e U)) U := by
  intro s hs r
  by_cases hr : r - e ∈ C
  · have hl := correction_agrees hd hs he hr (show Agrees s r r from fun _ _ => rfl)
    rw [sub_self, add_zero] at hl
    refine Or.inr ⟨decision_reliable hd hs he hr, ?_⟩
    rw [syndrome_record hu hr hl]
    exact Submodule.smul_mem _ _ (window_unit _ _)
  exact Or.inl (no_syndrome hu hr)

variable [Nonempty I]

def ditPass (C : LinearCode κ I) : Program G₁ Letters Letters :=
  interact (cell p) (cell p) (correctionDecision C) (verified C) (sumIntoRaw p)

theorem dit_moves (hu : SupportedRows C U) (he : hammingNorm e ≤ k)
    (hk : 0 < k)
    (hd : ((2 * (2 * k) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Wd)) :
    Moves (ditPass C) 1 (translated e U) U := by
  have hg := syndrome_effective hu he hd
  intro n A hn ha
  refine interact_moves (U := translated e U) (T := U)
    (cell p) (cell p) (correctionDecision C)
    (verified_source C) (sumIntoRaw p) ?_ hn ha
  exact fun s hs => hg s (hs.trans hk)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
