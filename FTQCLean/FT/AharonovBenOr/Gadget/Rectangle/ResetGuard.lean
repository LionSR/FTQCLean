/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetSector

/-!
# Leading double correction at the boundary of a damaged child

A clean pass has coded range on arbitrary inputs. A pass with faults
acts correctly on the correctable matrix space. With two consecutive
passes sharing a one-fault allowance, the first or the second one is
clean. The resulting operator has one factor acting as a decoder and
another supported on just the newly charged sites. No intermediate
syndrome measurement or extra ideal intervention is used.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeReset JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "M" => Matrix W W ℂ
local notation "C" => reedSolomon f.points (f.degree + 1)
local notation "D" => reedSolomon f.points (2 * f.degree + 1)
local notation "B" => zeroLabelCode f.points f.nz (2 * f.degree)
local notation "U" => weightedFourierCircuit p f.weights

local notation "Out" => Matrix W Q ℂ
local notation "In" => Matrix Q W ℂ

/-- On every coherent correctable input the record cannot learn the
logical value. No restriction is made on a fully damaged input. -/
def Reads (L : In) : Prop :=
  ∀ E ∈ f.sector f.budget, ∃ c : ℂ, L * E = c • (1 : Matrix Q Q ℂ)

/-- The two factors are shared by all columns of the actual matrix.
In particular they do not depend on a later choice of input state. -/
def Handoff (n : ℕ) (T : M) : Prop :=
  ∃ (E : Out) (L : In), E ∈ f.sector n ∧ f.Reads L ∧ T = E * L

def Confining (n : ℕ) (T : M) : Prop :=
  ∀ E ∈ f.sector f.budget, T * E ∈ f.sector n

theorem reads_of_reset {T : M} (ht : f.Resets T) (hc : f.Confining 0 T) :
    ∃ L, f.Reads L ∧ T = f.encodeWord * L := by
  obtain ⟨L, hL⟩ := ht
  refine ⟨L, ?_, hL⟩
  intro E he
  obtain ⟨a, ha⟩ := f.sector_zero (hc E he)
  refine ⟨a, ?_⟩
  have hh := congrArg (fun F => f.encodeWordᴴ * F) ha
  rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, f.encodeWord_gram, Matrix.one_mul,
    Matrix.mul_smul, f.encodeWord_gram] at hh
  exact hh

theorem reads_after {T : M} {L : In} {n : ℕ}
    (hl : f.Reads L) (ht : f.Confining n T) (hn : n ≤ f.budget) : f.Reads (L * T) := by
  intro E he
  rw [Matrix.mul_assoc]
  exact hl _ (f.sector_mono hn (ht E he))

theorem handoff_after_clean {T V : M} {n : ℕ}
    (ht : f.Resets T) (hc : f.Confining 0 T) (hv : f.Confining n V) :
    f.Handoff n (V * T) := by
  obtain ⟨L, hl, rfl⟩ := f.reads_of_reset ht hc
  exact ⟨_, L, hv _ (f.encoder_mem f.budget), hl, (Matrix.mul_assoc _ _ _).symm⟩

theorem handoff_before_clean {T V : M} {n : ℕ}
    (ht : f.Confining n T) (hn : n ≤ f.budget) (hv : f.Resets V) (hc : f.Confining 0 V) :
    f.Handoff 0 (V * T) := by
  obtain ⟨L, hl, rfl⟩ := f.reads_of_reset hv hc
  exact ⟨_, _, f.encoder_mem 0, f.reads_after hl ht hn, Matrix.mul_assoc _ _ _⟩

theorem handoff_good {T : M} {n : ℕ} (h : f.Handoff n T) : f.Confining n T := by
  obtain ⟨A, L, ha, hl, rfl⟩ := h
  intro E he
  obtain ⟨c, hc⟩ := hl E he
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one]
  exact Submodule.smul_mem _ _ ha

/-- This form is also useful when the final physical stage costs zero
columns even though a reserve operation was marked. -/
theorem handoff_both {T V : M} {a b : ℕ} (ha : a ≤ f.budget)
    (ht : f.Confining a T) (hv : f.Confining b V)
    (h : (a = 0 ∧ f.Resets T) ∨ (b = 0 ∧ f.Resets V)) :
    f.Handoff b (V * T) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact f.handoff_after_clean h ht hv
  exact f.handoff_before_clean ht ha h hv

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
