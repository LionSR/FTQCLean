/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialCoding
import FTQCLean.FT.AharonovBenOr.Network.Induction.SiteErrors
import FTQCLean.FT.AharonovBenOr.Network.Induction.RecoveryTests

/-!
# Concrete one-block probes for the polynomial code

The input tests are normalized XZ translates of the polynomial
encoder. The support can be any set of the allowed size. Prove
that the tests cover all local matrix units, including off-diagonal
errors on the damaged sites.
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

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

theorem shiftWord_gram (e z : W) : (shiftWord e z)ᴴ * shiftWord e z = 1 := by
  let P : QuditPauli p I := ⟨e, z, 0⟩
  change (QuditPauli.toMatrix P)ᴴ * QuditPauli.toMatrix P = 1
  rw [QuditPauli.conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]

theorem disturbed_gram (e z : W) : (f.disturbed e z)ᴴ * f.disturbed e z = 1 := by
  rw [disturbed, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (shiftWord e z)ᴴ, shiftWord_gram, Matrix.one_mul, encodeWord_gram]

theorem pauli_disturbed (P : QuditPauli p I) : QuditPauli.toMatrix P * f.encodeWord =
    QuditPauli.phaseChar p P.phase • f.disturbed P.x P.z := by
  have he : QuditPauli.toMatrix P = QuditPauli.phaseChar p P.phase • shiftWord P.x P.z := by
    ext x y
    simp [shiftWord, QuditPauli.toMatrix_apply, Matrix.smul_apply]
  rw [he, Matrix.smul_mul, disturbed]

theorem site_sector {T : Matrix W W ℂ} {n : ℕ}
    (ht : T ∈ siteErrors (fun _ : I => ZMod p) n) : T * f.encodeWord ∈ f.sector n := by
  rw [← GenPauli.span_toMatrix_weight_le (ι := I) (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) n] at ht
  refine Submodule.span_induction (p := fun (M : Matrix W W ℂ) _ => M * f.encodeWord ∈ f.sector n)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨P, hP, rfl⟩
    change QuditPauli.toMatrix P * f.encodeWord ∈ _
    rw [pauli_disturbed]
    refine (f.sector n).smul_mem _ (f.disturbed_mem (S := P.support) hP _ _ ?_ ?_)
    · intro i hi
      exact GenPauli.mem_support.mpr (Or.inl ((mem_wordSupport _ _).mp hi))
    · intro i hi
      exact GenPauli.mem_support.mpr (Or.inr ((mem_wordSupport _ _).mp hi))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact (f.sector n).add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact (f.sector n).smul_mem a hm

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)

def polynomialProbes : Probes (f.polynomialCoding hp hk) f.budget where
  tests := {E | ∃ (S : Finset I) (e z : W), S.card ≤ f.budget ∧ wordSupport e ⊆ S ∧
    wordSupport z ⊆ S ∧ E = f.disturbed e z}
  normalized := by
    rintro _ ⟨S, e, z, _, _, _, rfl⟩
    exact f.disturbed_gram e z
  sector _ := Iff.rfl
  covers := covers_of_siteErrors fun _ ht => f.site_sector ht

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
