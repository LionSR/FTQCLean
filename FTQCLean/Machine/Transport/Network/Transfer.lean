/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.Input
import FTQCLean.Machine.Transport.Array.Propagation
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeLocality

/-!
# From circuit light cones to transfer coefficients

The initial and final data carriers are chosen independently. For distant output
regions, split the *input* data according to which carriers lie in the first backward
cone. The initial basis ancillas and the maximally mixed data factor across this cut.
No bound on the total number of atoms enters this argument.
-/

open Finset Matrix LocalCode

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {m : FlatCircuit A} {p q : A → Point} {L : ℕ}

local notation "D" => Matrix (δ → F2) (δ → F2) ℂ

/-- Exact pullback on the data register. -/
theorem dataFamily_adjoint (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2) (P : D) :
    (dataFamily m g f a univ).adjoint.map P =
      (initAncilla g a)ᴴ * m.pull (placeData f P) * initAncilla g a := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  rw [← KrausFamily.trace_map_mul, dataFamily_map, trace_discard_mul]
  change (m.recordFamily.map (initAncilla g a * X * (initAncilla g a)ᴴ) * placeData f P).trace = _
  rw [KrausFamily.trace_map_mul, Matrix.mul_assoc, Matrix.mul_assoc (initAncilla g a),
    Matrix.trace_mul_comm (initAncilla g a)]
  simp only [FlatCircuit.pull, Matrix.mul_assoc]

theorem dataFamily_isTP (hh : m.MeasHermitian) (g f : δ ↪ A) (a : A → F2) :
    (dataFamily m g f a univ).IsTP := by
  have h (K : KrausFamily (δ → F2) (δ → F2)) : K.effect = K.adjoint.map 1 := by
    simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.effect, Matrix.mul_one,
      conjTranspose_conjTranspose]
  rw [KrausFamily.isTP_iff_effect_eq_one, h, dataFamily_adjoint, placeData_one,
    FlatCircuit.pull_one hh, compress_initAncilla, submatrix_one _ (fill_injective g a)]

theorem dataFamily_transfer (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2) (P R : D) :
    (dataFamily m g f a univ).transfer P R =
      basisTrace g a (m.pull (placeData f P) * (placeData g R)ᴴ) := by
  rw [KrausFamily.transfer, dataFamily_adjoint, Matrix.mul_assoc,
    ← placeData_initAncilla, ← placeData_adjoint, ← Matrix.mul_assoc, Matrix.mul_assoc
      (initAncilla g a)ᴴ, compress_initAncilla]
  rfl

/-- Partition the data inputs by the first backward cone. This partition agrees
with the output cut on both regions whenever matched data labels are close. -/
theorem Causal.factor_cut (h : Causal m p q L) (g f : δ ↪ A) (a : A → F2)
    {U V : Finset δ} (he : IsSeparated (spacing (q ∘ f)) (2 * L + 1) U V) :
    ∃ W : Finset δ, ((∀ i, span (p (g i), q (f i)) ≤ L) → U ⊆ W ∧ V ⊆ Wᶜ) ∧
      ∀ ⦃P Q R T : D⦄, P.IsSupportedOn U → Q.IsSupportedOn V →
        R.IsSupportedOn W → T.IsSupportedOn Wᶜ →
        (Fintype.card (δ → F2) : ℂ) * (dataFamily m g f a univ).transfer (P * Q) (R * T) =
          (dataFamily m g f a univ).transfer P R * (dataFamily m g f a univ).transfer Q T := by
  have he' : IsSeparated (spacing q) (2 * L + 1) (U.map f) (V.map f) := by
    intro i hi j hj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
    exact he x hx y hy
  let S := cone p q L (U.map f)
  have hd := cone_disjoint p he'
  let W := univ.filter fun i => g i ∈ S
  have hw : W.map g ⊆ S := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2
  have hw' : Wᶜ.map g ⊆ Sᶜ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact mem_compl.mpr fun hj' => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, hj'⟩)
  refine ⟨W, ?_, ?_⟩
  · intro hm
    constructor
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,
        mem_cone.mpr ⟨f i, mem_map_of_mem f hi, hm i⟩⟩
    · exact fun i hi => mem_compl.mpr fun h' => disjoint_left.mp hd (mem_filter.mp h').2
        (mem_cone.mpr ⟨f i, mem_map_of_mem f hi, hm i⟩)
  intro P Q R T hp hq hr ht
  have hP := placeData_support f hp
  have hQ := placeData_support f hq
  have hR := (placeData_support g hr).mono hw
  have hT := (placeData_support g ht).mono hw'
  have hX := h.support hP
  have hY := (h.support hQ).mono (show cone p q L (V.map f) ⊆ Sᶜ from
    fun _ hi => mem_compl.mpr (disjoint_left.mp hd.symm hi))
  rw [dataFamily_transfer, dataFamily_transfer, dataFamily_transfer, placeData_mul, placeData_mul,
    h.product he' hP hQ, hR.commute_of_disjoint hT disjoint_compl_right, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (m.pull (placeData f Q)),
    hY.commute_of_disjoint hR.conjTranspose disjoint_compl_left, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (m.pull (placeData f Q))]
  exact basisTrace_product g a (hX.mul hR.conjTranspose) (hY.mul hT.conjTranspose)
    disjoint_compl_right

/-- Separated data outputs have independent transfer coefficients for suitable
complementary input sets, even if the initial and final data labels differ. -/
theorem Causal.factors (h : Causal m p q L) (g f : δ ↪ A) (a : A → F2) :
    (dataFamily m g f a univ).FactorsAt (spacing (q ∘ f)) (2 * L + 1) := by
  intro U V he
  obtain ⟨W, _, hf⟩ := h.factor_cut g f a he
  exact ⟨W, hf⟩

end AtomArray.Transport
