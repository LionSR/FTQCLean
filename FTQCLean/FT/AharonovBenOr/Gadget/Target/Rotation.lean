/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Instrument
import FTQCLean.Circuit.MatrixIsometry
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryVerifiedTarget

/-!
# Physical Fourier rotation of a freshly verified resource

An arbitrary complete one-dit replacement at the selected coordinate
is compiled into the full tensor layer. All other coordinates undergo
their intended weighted Fourier gates and the factory label stays live.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.NativeSource

open FTQCLean.CircuitGram
open RecoveryFaultSets RecoveryFaultLocations RecoveryVerifiedTarget PreparedFactory

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Small" => Matrix D D ℂ
local notation "Big" => Matrix W W ℂ

def proceed (s : Source I p) (L : KrausFamily W W) (h : L.IsTP) : Source I p where
  Label := s.Label × L.Index
  ket a := L.op a.2 *ᵥ s.ket a.1
  gram := by
    rw [Fintype.sum_prod_type, ← s.gram]
    exact sum_congr rfl fun a _ => kraus_pair_sum L.op h (s.ket a) (s.ket a)

def rotate (c : I → (ZMod p)ˣ) (s : Source I p) : Source I p where
  Label := s.Label
  ket a := (weightedFourierCircuit p c).op *ᵥ s.ket a
  gram := by
    rw [← s.gram]
    exact sum_congr rfl fun a _ => dotProduct_unitary_mulVec _
      (Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup)
      (s.ket a) (s.ket a)

def place (i : I) : Small →+* Big where
  toFun := ManyBody.placeAt (X := fun _ : I => ZMod p) i
  map_zero' := by ext; simp [ManyBody.placeAt_apply]
  map_one' := ManyBody.placeAt_one (X := fun _ : I => ZMod p) i
  map_add' K L := ManyBody.placeAt_add (X := fun _ : I => ZMod p) i K L
  map_mul' K L := ManyBody.placeAt_mul (X := fun _ : I => ZMod p) i K L

theorem place_star (i : I) (K : Small) : place i Kᴴ = (place i K)ᴴ :=
  ManyBody.placeAt_conjTranspose (X := fun _ : I => ZMod p) i K

theorem place_gram (i : I) (K : KrausFamily D D) (h : K.IsTP) :
    ∑ a, (place i (K.op a))ᴴ * place i (K.op a) = 1 :=
  placeFamily_isTP (place i) (place_star i) h

def layer (c : I → (ZMod p)ˣ) (i : I) (K : KrausFamily D D) : KrausFamily W W :=
  ⟨K.Index, fun a => fourierReplacement .forward c i (K.op a)⟩

set_option maxHeartbeats 800000 in
-- Elaboration involves both tensor and single-site embeddings of the same operator.
theorem layer_tp (c : I → (ZMod p)ˣ) (i : I) {K : KrausFamily D D}
    (h : K.IsTP) : (layer c i K).IsTP := by
  let U := (weightedFourierCircuit p c).op
  let V := (FourierDirection.forward.factor (c i))ᴴ
  have hU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
  have hV : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (FourierDirection.factor_unitary .forward (c i))
  have hh : (place i V)ᴴ * place i V = 1 := by
    rw [← place_star, ← map_mul, hV, map_one]
  let L := place i V * U
  have hL : Lᴴ * L = 1 := by
    unfold L
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (place i V)ᴴ, hh, Matrix.one_mul, hU]
  have he (a : K.Index) : (layer c i K).op a = place i (K.op a) * L := by
    change fourierReplacement .forward c i (K.op a) = _
    rw [fourierReplacement_post, fourierLayer_forward]
    change place i (K.op a * V) * U = place i (K.op a) * (place i V * U)
    rw [map_mul, Matrix.mul_assoc]
  change ∑ a : K.Index, ((layer c i K).op a)ᴴ * (layer c i K).op a = 1
  calc
    _ = Lᴴ * (∑ a, (place i (K.op a))ᴴ * place i (K.op a)) * L := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [he, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [place_gram i K h, Matrix.mul_one, hL]

def badRotation (c : I → (ZMod p)ˣ) (s : Source I p) (i : I)
    (K : KrausFamily D D) (h : K.IsTP) : Source I p := proceed s (layer c i K) (layer_tp c i h)

theorem rotation_support (c : I → (ZMod p)ˣ) (s : Source I p) (i : I)
    (K : KrausFamily D D) (h : K.IsTP) {u : W → ℂ}
    (hs : ∀ a, ∃ t : ℂ, (rotate c s).ket a = t • u) :
    ∀ a, SelectedSupport p u ((badRotation c s i K h).ket a) := by
  rintro ⟨a, j⟩
  obtain ⟨t, ht⟩ := hs a
  exact faulty_rotation_of_clean p c i (K.op j) t ht

end

end FTQCLean.AharonovBenOr.NativeSource
