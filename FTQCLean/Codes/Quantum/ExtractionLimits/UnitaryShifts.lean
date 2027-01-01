/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeLocality
import FTQCLean.ForMathlib.Matrix.LinePacking
import FTQCLean.Quantum.Channel.UnitaryTransfer

/-!
# Syndrome shifts with a unitary pullback

The shifts of supported Paulis with unitary pullback form a subspace.
Every refined instrument branch has equally large overlaps with the
orthogonal translates of any framed syndrome line under those Paulis.
-/

open Matrix Finset Pauli
open scoped Matrix.Norms.Frobenius

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {M : B → Pauli ι}

local notation "D" => Matrix (ι → F2) (ι → F2) ℂ

namespace Pauli

/-- Target line for a reported syndrome and Pauli byproduct. -/
noncomputable def frameLine (M : B → Pauli ι) (s : B → F2) (F : Pauli ι) : D :=
  toMatrix F * (syndromeSpace M s).projMatrix

theorem frameLine_orthogonal (h : ∀ j, (M j).IsHermitian) (s : B → F2) (F : Pauli ι)
    {E : Pauli ι} (hn : syndrome M E ≠ 0) (R : D) :
    hsPair (frameLine M s F) (KrausFamily.twoSided (toMatrix E) R (frameLine M s F)) = 0 := by
  have he : syndrome M (F⁻¹ * E * F) ≠ 0 := by
    rw [syndrome_mul, syndrome_mul, syndrome_inv, add_right_comm, F2.vec_add_self, zero_add]
    exact hn
  have hz := pair_zero_of_shift h s he R
  simp only [hsPair, map_mul, ← conjTranspose_toMatrix, Matrix.mul_assoc] at hz
  simp only [hsPair, frameLine, KrausFamily.twoSided_apply, conjTranspose_mul, Matrix.mul_assoc]
  exact hz

end Pauli

namespace KrausFamily

variable {K : KrausFamily (ι → F2) (ι → F2)} {U : Finset ι}

/-- A channel either kills each Pauli observable or pulls it back to a unitary.
This is used only in the quantitative readout bound. -/
def SharpOnPaulis (K : KrausFamily (ι → F2) (ι → F2)) : Prop :=
  ∀ P : Pauli ι, K.adjoint.map (toMatrix P) ≠ 0 →
    K.adjoint.map (toMatrix P) ∈ unitaryGroup (ι → F2) ℂ

/-- Syndrome directions transmitted without attenuation on `U`. -/
def IsTP.unitaryShifts (h : K.IsTP) (M : B → Pauli ι) (U : Finset ι) :
    Submodule F2 (B → F2) := by
  let p (x : B → F2) := ∃ P : Pauli ι, syndrome M P = x ∧ (toMatrix P).IsSupportedOn U ∧
    K.adjoint.map (toMatrix P) ∈ unitaryGroup (ι → F2) ℂ
  have h0 : p 0 := by
    refine ⟨1, syndrome_one _, ?_, ?_⟩
    · rw [map_one]
      exact isSupportedOn_one _
    · rw [map_one, h.adjoint_one]
      exact one_mem _
  refine ⟨⟨⟨{x | p x}, ?_⟩, h0⟩, ?_⟩
  · rintro _ _ ⟨P, rfl, hP, hp⟩ ⟨Q, rfl, hQ, hq⟩
    refine ⟨P * Q, syndrome_mul _ _ _, ?_, ?_⟩
    · rw [map_mul]
      exact hP.mul hQ
    rw [map_mul, h.adjoint_mul_of_unitary (toMatrix_mem_unitaryGroup Q) hq]
    exact mul_mem hp hq
  intro r x hx
  rcases F2.eq_zero_or_eq_one r with rfl | rfl
  · rw [zero_smul]
    exact h0
  rw [one_smul]
  exact hx

theorem IsTP.mem_unitaryShifts (h : K.IsTP) {x : B → F2} :
    x ∈ h.unitaryShifts M U ↔ ∃ P : Pauli ι, syndrome M P = x ∧ (toMatrix P).IsSupportedOn U ∧
      K.adjoint.map (toMatrix P) ∈ unitaryGroup (ι → F2) ℂ := Iff.rfl

/-- Each of the transmitted shifts gives a distinct orthogonal line with the
same overlap, even when the frame and report depend on the Kraus index. -/
theorem IsTP.unitary_shift_bound (h : K.IsTP) (hH : ∀ j, (M j).IsHermitian)
    {I : Type} [Fintype I] (σ : I → B → F2) (hi : Function.Injective σ)
    (hs : ∀ x, σ x ∈ h.unitaryShifts M U)
    (s : K.Index → B → F2) (F : K.Index → Pauli ι) :
    (Fintype.card I : ℝ) * (K.instrumentScore fun i => frameLine M (s i) (F i)) ≤ 1 := by
  choose P hP using fun x => h.mem_unitaryShifts.mp (hs x)
  let R := fun x => K.adjoint.map (toMatrix (P x))
  rw [instrumentScore, ← mul_div_assoc, div_le_one (by positivity), ← h.sum_sq_norm, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  let Z := frameLine M (s i) (F i)
  rw [← card_univ]
  refine lineWeight_orthogonal Z _ _ (fun x => twoSided (toMatrix (P x)) (R x) Z) ?_ ?_ ?_
  · intro x _
    have hu := toMatrix_mem_unitaryGroup (P x)
    have he := hsPair_twoSided_unitary hu (hP x).2.2 Z (K.op i)
    rwa [h.fixed_of_unitary hu (hP x).2.2] at he
  · exact fun x _ => hsPair_twoSided_unitary (toMatrix_mem_unitaryGroup _) (hP x).2.2 _ _
  intro x _ y _ hne
  rw [hsPair_twoSided_both, conjTranspose_toMatrix, ← map_mul]
  refine frameLine_orthogonal hH _ _ ?_ _
  rw [syndrome_mul, syndrome_inv, (hP x).1, (hP y).1, Ne, F2.vec_add_eq_zero_iff]
  exact fun he => hne (hi he.symm)

end KrausFamily
