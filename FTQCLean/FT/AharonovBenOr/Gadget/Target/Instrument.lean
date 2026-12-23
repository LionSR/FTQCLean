/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Delivery
import FTQCLean.FT.AharonovBenOr.Gadget.Native.LeadingRectangle

/-!
# Complete preparation, extraction and private recovery channels

Fresh sources are normalized across the joint factory records, including
rejection. The physical output is a matrix on the data for every
configuration of the remaining wires. This retains both raw reports and
all other recovery work as part of the Kraus label.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault
open RepeatedExtraction (wordBasis)
open PreparedFactory

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Op" => Matrix W W ℂ

noncomputable local instance sourceEnv : Fintype Env := inferInstance

/-- A fresh unnormalized ket for each record, with unit total mass. -/
structure Source (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [Fact p.Prime] where
  Label : Type
  [finite : Fintype Label]
  ket : Label → (I → ZMod p) → ℂ
  gram : ∑ l, ∑ x, star (ket l x) * ket l x = 1

attribute [instance] Source.finite

def Source.pure (u : W → ℂ) (h : ∑ x, star (u x) * u x = 1) : Source I p :=
  ⟨Unit, fun _ => u, by simpa using h⟩

def Source.uniform (C : LinearCode (ZMod p) I) : Source I p :=
  .pure (syndromeTarget C.toAddSubgroup) (syndromeTarget_normalized _)

variable (d : I → Source I p)

/-- Wiring only, with the input data untouched. -/
def prepare : KrausFamily W In :=
  ⟨(∀ j, (d j).Label), fun a => install fun j => (d j).ket (a j)⟩

private theorem install_gram (τ : I → W → ℂ) (x y : W) :
    ((install τ)ᴴ * install τ) x y =
      (1 : Op) x y * ∏ j, (∑ z, star (τ j z) * τ j z) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp wordBasis.symm, Fintype.sum_prod_type,
    Fintype.prod_sum (κ := fun _ : I => W)]
  rw [sum_eq_single x]
  · by_cases h : x = y
    · subst y
      simp only [Matrix.conjTranspose_apply, install, Matrix.of_apply, Equiv.apply_symm_apply,
        Matrix.one_apply, ↓reduceIte, one_mul, star_prod, prod_mul_distrib]
    · simp [Matrix.conjTranspose_apply, install, Matrix.one_apply, h]
  · intro z _ h
    simp [Matrix.conjTranspose_apply, install, Matrix.one_apply, h]
  · simp

theorem prepare_tp : (prepare d).IsTP := by
  change ∑ a : (∀ j, (d j).Label), (install (fun j => (d j).ket (a j)))ᴴ *
    install (fun j => (d j).ket (a j)) = 1
  ext x y
  rw [Matrix.sum_apply]
  simp only [install_gram, ← mul_sum]
  have h := Fintype.prod_sum (κ := fun j => (d j).Label)
    (fun j a => ∑ z, star ((d j).ket a z) * (d j).ket a z)
  rw [← h]
  simp only [Source.gram, prod_const_one, mul_one]

def Quality (C : LinearCode (ZMod p) I) (D : Finset I) : Prop :=
  (∀ j ∉ D, ∀ a, ∃ c : ℂ, (d j).ket a = c • stock C j) ∧
  (∀ j ∈ D, ∀ a, SelectedSupport p (stock C j) ((d j).ket a))

theorem prepare_delivery {s : Schedule I} {C : LinearCode (ZMod p) I}
    {D : Finset I} (h : Quality d C D) (a : (prepare d).Index)
    (H : ExtractionHistory s p) :
    evalHistory H.steps * (prepare d).op a ∈
      deliverySpace s C (H.coordinates.card + D.card) :=
  deliver C D (fun j => (d j).ket (a j)) (fun j hj => h.1 j hj (a j))
    (fun j hj => h.2 j hj (a j)) (H.mem le_rfl)

/-- The data matrix in one configuration of all output work wires. -/
def slice (k : Env) : Matrix Out W ℂ →ₗ[ℂ] Op where
  toFun M := M.submatrix (fun y => outputSplit.symm (y, k)) id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def splitWork (K : KrausFamily W Out) : KrausFamily W W :=
  ⟨K.Index × Env, fun a => slice a.2 (K.op a.1)⟩

theorem splitWork_tp {K : KrausFamily W Out} (h : K.IsTP) : (splitWork K).IsTP := by
  change ∑ a : K.Index × Env, (slice a.2 (K.op a.1))ᴴ * slice a.2 (K.op a.1) = 1
  rw [Fintype.sum_prod_type, ← show ∑ a, (K.op a)ᴴ * K.op a = 1 from h]
  apply sum_congr rfl
  intro a _
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply, ← Equiv.sum_comp outputSplit.symm,
    Fintype.sum_prod_type, sum_comm]
  rfl

/-- An actual half-round. Reserve and blank work allocation are ideal
here. Every addressed gate, including each listed wait, acts in sequence. -/
def half (A : KrausFamily In In) (T : KrausFamily Out Out) : KrausFamily W W :=
  let D := A.comp (prepare d)
  splitWork ⟨D.Index × T.Index, fun a =>
    T.op a.2 * basisInjection (attachTailEmbedding 0) * D.op a.1⟩

theorem half_tp {A : KrausFamily In In} {T : KrausFamily Out Out}
    (hA : A.IsTP) (hT : T.IsTP) : (half d A T).IsTP := by
  apply splitWork_tp
  exact kraus_stitch_gram _ _ _ (basisInjection_gram _) (hA.comp (prepare_tp d)) hT

def rotated (c : I → (ZMod p)ˣ) (K : KrausFamily W W) : KrausFamily W W :=
  let U := weightedFourierCircuit p c
  ⟨K.Index, fun a => U.adjoint.op * K.op a * U.op⟩

theorem rotated_tp (c : I → (ZMod p)ˣ) {K : KrausFamily W W} (h : K.IsTP) :
    (rotated c K).IsTP := by
  let U := weightedFourierCircuit p c
  have hU : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hV : U.adjoint.opᴴ * U.adjoint.op = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  change ∑ a, (U.adjoint.op * K.op a * U.op)ᴴ * (U.adjoint.op * K.op a * U.op) = 1
  calc
    _ = U.opᴴ * (∑ a, (K.op a)ᴴ * K.op a) * U.op := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.adjoint.opᴴ U.adjoint.op, hV, Matrix.one_mul]
    _ = 1 := by rw [show ∑ a, (K.op a)ᴴ * K.op a = 1 from h, Matrix.mul_one, hU]

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets
