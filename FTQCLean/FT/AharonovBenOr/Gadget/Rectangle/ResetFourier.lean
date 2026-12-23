/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetHalf
import FTQCLean.FT.AharonovBenOr.Gadget.Native.PolynomialFrame
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.CoherentReadoutSupport

/-!
# Recognition of clean output columns by the polynomial encoder

First the dit check confines the column to degree d. The physical
Fourier rotation turns this into a translation symmetry. After the
phase check this symmetry and the second support constraint determine
a complementary encoded word, so the inverse rotation lands in the
original quantum code.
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

def encodeWord : Matrix W Q ℂ := Matrix.of fun x a =>
  polynomialLabelKet f.points f.nz f.degree a x

theorem encodeWord_gram : f.encodeWordᴴ * f.encodeWord = 1 := by
  ext a b
  rw [Matrix.one_apply]
  exact polynomialLabelKet_gram f.points f.inj f.nz (d := f.degree) (by
    have := f.length
    omega) a b

theorem code_orthogonal (z : W) (hz : z ∈ B) (x : W) (hx : x ∈ C) :
    x ⬝ᵥ weightedFourierWord f.weights z = 0 := by
  have he : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have hd : Fintype.card I - 2 * f.degree = f.degree + 1 := by rw [f.length]; omega
  have hx' : x ∈ reedSolomon f.points (Fintype.card I - 2 * f.degree) := by rwa [hd]
  have h := (weightedAnnihilator_iff_reedSolomon f.points f.inj f.nz he x).mpr hx' z hz
  calc
    _ = z ⬝ᵥ weightedFourierWord f.weights x := by
      apply Finset.sum_congr rfl
      intro i _
      change x i * ((f.weights i : Q) * z i) = z i * ((f.weights i : Q) * x i)
      ring
    _ = 0 := h

theorem forward_invariant (v : W → ℂ) (h : Inside C v) :
    Invariant B ((U).op *ᵥ v) := by
  let ψ : Unit × W → ℂ := fun a => v a.2
  have ht := referenceFourier_invariant_of_support f.weights B C f.code_orthogonal ψ
    (fun a => h a.2)
  intro x z hz
  have he := ht () x z hz
  rw [referenceWeightedFourier, referenceWord_mulVec, referenceWord_mulVec] at he
  exact he

theorem inverse_encoded (v : W → ℂ) (h : Inside D v) (hv : Invariant B v) :
    ∃ a : Q → ℂ, (U).adjoint.op *ᵥ v = f.encodeWord *ᵥ a := by
  let ψ : Unit × W → ℂ := fun a => v a.2
  have he : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have hd : f.degree < Fintype.card I := by omega
  have heq : Fintype.card I - f.degree - 1 = 2 * f.degree := by rw [f.length]; omega
  obtain ⟨η, hη⟩ := exists_jointKet_of_invariant f.points f.inj f.nz he ψ
    (fun a => h a.2) (fun _ => hv)
  obtain ⟨ξ, hξ⟩ := referenceInverseFourier_jointKet f.points f.inj f.nz hd η
  rw [heq, ← hη] at hξ
  refine ⟨fun a => ξ ((), a), ?_⟩
  funext x
  have hx := congrFun hξ ((), x)
  rw [referenceWeightedInverseFourier, referenceWord_mulVec] at hx
  refine hx.trans ?_
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Operator form of arbitrary-input clean reset. -/
def Resets (T : M) : Prop := ∃ L : Matrix Q W ℂ, T = f.encodeWord * L

theorem resets_of_columns (T : M) (h : ∀ v : W → ℂ, ∃ a, T *ᵥ v = f.encodeWord *ᵥ a) :
    f.Resets T := by
  choose a ha using fun i => h (fun x => (1 : M) x i)
  refine ⟨Matrix.of fun b i => a i b, ?_⟩
  ext x i
  calc
    _ = (T * (1 : M)) x i := by rw [Matrix.mul_one]
    _ = _ := congrFun (ha i) x

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
