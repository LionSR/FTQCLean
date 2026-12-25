/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterRetryLayout
import FTQCLean.FT.Threshold.SteaneOuterResidentRead

/-! # Destructive read of the delivered zero or plus preparation

Append the 49 ideal QICLean leaf measurements in the matching basis.
Each fixed factory and EC transcript retains its complex coefficient.
The one-charge release guarantee suffices for a correct displayed eigenbit. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.Extraction Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Retry

private theorem clean_read (a : Axis) :
    BareRead.Nested.readTwice a 1 = piKronecker fun _ : Wire => basisBlock a := by
  have one : Bare.matrix 1 = 1 := by
    ext x y
    simp [Bare.matrix,Matrix.one_apply,funext_iff]
  apply congrArg piKronecker
  funext j
  ext m x
  unfold BareRead.Nested.rows BareRead.circuit
  rw [Matrix.of_apply,Circuit.kraus_ofLayer]
  unfold BareRead.layer
  rw [Layer.kraus_ofOnsite]
  change (∏ i, (BareRead.basis a * Bare.matrix 1) (m i) (x i)) = _
  simp [one,basisBlock,piKronecker_apply]

private theorem twice_basis (a : Axis) : BareRead.basis a * BareRead.basis a = 1 := by
  cases a
  · simp [BareRead.basis]
  · have coeff : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
      norm_num
    have two (f : F2 → ℂ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
    ext x y
    rw [BareRead.basis,Qubit.hadamard,Matrix.smul_mul,Matrix.mul_smul,smul_smul,coeff,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,two]
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
      norm_num [show (1 : F2).val = 1 from rfl,Matrix.one_apply]

theorem read_target (a : Axis) (E : Frames) :
    BareRead.Nested.readTwice a 1 *ᵥ applyFrames E (target a) =
      applyFrames (fun j => inBasis a (E j)) zero := by
  let B := piKronecker fun _ : Wire => basisBlock a
  have square : B * B = 1 := by
    simp only [B,basisBlock,piKronecker_mul,twice_basis,piKronecker_one]
  have turn (j : Wire) : basisBlock a * Pauli.toMatrix (E j) =
      Pauli.toMatrix (inBasis a (E j)) * basisBlock a := by
    cases a
    · simp [basisBlock,BareRead.basis,inBasis]
    · exact Clifford.transversalH_mul_toMatrix _
  have commute : B * frameMatrix E = frameMatrix (fun j => inBasis a (E j)) * B := by
    simp only [B,frameMatrix,piKronecker_mul,turn]
  rw [← frames_matrix,clean_read,← basis_zero a,mulVec_mulVec]
  change (B * frameMatrix E) *ᵥ (B *ᵥ _) = _
  rw [commute,mulVec_mulVec,Matrix.mul_assoc,square,Matrix.mul_one,frames_matrix]

theorem read_branch (h : History) (a : Axis) (s : OldPair) (d : OldPair → ℂ) (r : Record) :
    BareRead.Nested.readTwice a 1 *ᵥ run h a s d r = coefficient h a s d r •
      applyFrames (fun j => inBasis a (residual h a r.port j)) zero := by
  rw [transfer,mulVec_smul,read_target]

theorem read_mass (h : History) (a : Axis) (s : OldPair) (d : OldPair → ℂ) (r : Record) :
    mass (BareRead.Nested.readTwice a 1 *ᵥ run h a s d r) = mass (run h a s d r) := by
  have scaled (c : ℂ) (v : Vector) : mass (c • v) = Complex.normSq c * mass v := by
    change (∑ y, Complex.normSq (c * v y)) = _
    simp only [Complex.normSq_mul,← mul_sum]
    rfl
  rw [read_branch,transfer,scaled,scaled,frame_mass,frame_mass,← Resident.zero_target,
    target_mass,target_mass]

theorem read_display {h : History} {Φ : Finset Site} (ins : Confined h Φ) (one : Φ.card ≤ 1)
    (a : Axis) (s : OldPair) (d : OldPair → ℂ) (r : Record) (m : Words)
    (nz : (BareRead.Nested.readTwice a 1 *ᵥ run h a s d r) m ≠ 0) :
    r.port ≠ .exhausted ∧ BareRead.Nested.display m = 0 := by
  have live : run h a s d r ≠ 0 := by
    intro eq
    simp [eq] at nz
  obtain ⟨yes,small,_⟩ := one_record ins one a s d r live
  let E := residual h a r.port
  have bounded (j : Wire) : (E j).weight ≤ 1 := by
    rw [GenPauli.weight_eq_card_support]
    have sub : (E j).support.map (Function.Embedding.sectR j Wire) ⊆ Resident.leafSupport E := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact mem_filter.mpr ⟨mem_univ _,hi⟩
    exact (by simpa only [card_map] using card_le_card sub :
      (E j).support.card ≤ (Resident.leafSupport E).card).trans small
  have codes : decoded (fun j => (inBasis a (E j)).x) = 0 := by
    funext j
    change BareRead.reported (inBasis a (E j)).x = 0
    have quiet : BareRead.whole (1 : BareRead.Bank) = 1 := by decide +kernel
    simpa only [BareRead.measured,quiet,one_mul] using
      BareRead.flip_of_one a 1 (E j) (by rw [quiet]; simpa using bounded j)
  rw [read_branch,Pi.smul_apply,smul_eq_mul] at nz
  refine ⟨yes,(Resident.display_zero _ m (right_ne_zero_of_mul nz)).trans ?_⟩
  rw [codes]
  decide +kernel

end Steane713.Ancilla.Preparation.Outer.Retry
