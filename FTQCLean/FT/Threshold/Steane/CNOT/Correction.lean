/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Circuit

/-!
# Correcting a pair of Steane blocks on fixed physical transcripts

The clean boundary accepts one correctable error on each block, at possibly
different wires. A single faulty boundary acting on clean encoded data has a
residual operator on its own bank. All identities hold on the full two-block code.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.HadamardRect (Shift common_error uniform_scalar hadamard_encoded)
open Steane713.Syndrome.Layout.ThreeRound (Circuit)
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript)
open GateTeleportation (tensorBlock)
open scoped Kronecker

namespace Steane713.Syndrome.CNOT

structure Boundary where
  control : Transcript
  target : Transcript

noncomputable def Boundary.run (b : Boundary) (c t : Circuit) : EndPair :=
  blocks (b.control.branch c) (b.target.branch t)

noncomputable abbrev Boundary.ideal (b : Boundary) := b.run .ideal .ideal

/-- Independent one-error Paulis on the two blocks, applied to the same joint ket. -/
noncomputable def near (d : State) : Submodule ℂ State :=
  Submodule.span ℂ {v | ∃ P Q : Pauli Wire, P.weight ≤ 1 ∧ Q.weight ≤ 1 ∧ errorOp P Q d = v}

theorem pair_mem {P Q : Pauli Wire} (hp : P.weight ≤ 1) (hq : Q.weight ≤ 1) (d : State) :
    errorOp P Q d ∈ near d := Submodule.subset_span ⟨P, Q, hp, hq, rfl⟩

theorem self_near (d : State) : d ∈ near d := by
  simpa [errorOp, show Gadget.twoBlockPauli ((1 : Pauli Wire), 1) = 1 from map_one _] using
    pair_mem (P := 1) (Q := 1) (by simp) (by simp) d

private theorem preimage_h {x : Ket} (hx : x ∈ code.codeSpace) :
    ∃ y ∈ code.codeSpace, H *ᵥ y = x := by
  rwa [← Steane713.map_codeSpace_transversalH] at hx

/-- Single-block branch coefficients indexed by the actual transcript, common to
all encoded inputs. Precomposition with the logical Hadamard reuses the one-block proof. -/
theorem expansion_of_errorSpan (L : EndBlock) (h : ∀ x ∈ code.codeSpace, L x ∈ errorSpan x) :
    ∃ a : Shift → ℂ, ∀ x ∈ code.codeSpace, L x = ∑ e, a e • act e.pauli x := by
  obtain ⟨a, ha⟩ := common_error (L.comp H.mulVecLin) fun _ hx => h _ (hadamard_encoded hx)
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := preimage_h hx
  exact ha y hy

theorem single_expansion (b : Transcript) (c : Circuit) :
    ∃ a : Shift → ℂ, ∀ x ∈ code.codeSpace, b.branch c x = ∑ e, a e • act e.pauli x :=
  expansion_of_errorSpan _ fun _ hx => b.clean c hx

theorem single_scalar (b : Transcript) (E : EndBlock)
    (h : ∀ x ∈ code.codeSpace, E x ∈ errorSpan x) :
    ∃ a : ℂ, ∀ x ∈ code.codeSpace, b.branch .ideal (E x) = a • x := by
  let L := (b.branch .ideal).comp (E.comp H.mulVecLin)
  have line (x : Ket) (hx : x ∈ code.codeSpace) : L x ∈ ℂ ∙ (H *ᵥ x) := by
    change b.branch .ideal (E (H *ᵥ x)) ∈ _
    exact b.corrects (hadamard_encoded hx) (h (H *ᵥ x) (hadamard_encoded hx))
  obtain ⟨a, ha⟩ := uniform_scalar L line
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := preimage_h hx
  exact ha y hy

private theorem tensor_factors (a b : ℂ) (x y : Ket) :
    tensorBlock (a • x) (b • y) = (a * b) • tensorBlock x y := by
  funext s
  simp only [tensorBlock, Pi.smul_apply, smul_eq_mul]
  ring

theorem blocks_scalar_on_code (A B L₁ L₂ : EndBlock) (L : EndPair) (a c : ℂ)
    (prod : ∀ x y, L (tensorBlock x y) = tensorBlock (L₁ x) (L₂ y))
    (ha : ∀ x ∈ code.codeSpace, A (L₁ x) = a • x)
    (hc : ∀ y ∈ code.codeSpace, B (L₂ y) = c • y) (d : State) (hd : d ∈ Encoded) :
    blocks A B (L d) = (a * c) • d := by
  apply encoded_ext ((blocks A B).comp L) ((a * c) • (LinearMap.id : EndPair)) _ hd
  intro x hx y hy
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [prod, blocks_product, ha x hx, hc y hy, tensor_factors]

/-- Any tensor product of two fixed maps correctable on their respective blocks
has a single joint transcript amplitude on all entangled encoded kets. -/
theorem Boundary.correct_product (b : Boundary) (L : EndPair) (E F : EndBlock)
    (prod : ∀ x y, L (tensorBlock x y) = tensorBlock (E x) (F y))
    (he : ∀ x ∈ code.codeSpace, E x ∈ errorSpan x)
    (hf : ∀ y ∈ code.codeSpace, F y ∈ errorSpan y) :
    ∃ k : ℂ, ∀ d ∈ Encoded, b.ideal (L d) = k • d := by
  obtain ⟨a, ha⟩ := single_scalar b.control E he
  obtain ⟨c, hc⟩ := single_scalar b.target F hf
  exact ⟨a * c, blocks_scalar_on_code (b.control.branch .ideal) (b.target.branch .ideal) E F L a c
    prod ha hc⟩

theorem Boundary.clean_scalar (b : Boundary) : ∃ k : ℂ, ∀ d ∈ Encoded, b.ideal d = k • d :=
  b.correct_product LinearMap.id LinearMap.id LinearMap.id (fun _ _ => rfl)
    (fun _ _ => self_mem _) (fun _ _ => self_mem _)

theorem Boundary.corrects (b : Boundary) {d v : State} (hd : d ∈ Encoded) (hv : v ∈ near d) :
    b.ideal v ∈ ℂ ∙ d := by
  refine Submodule.mem_comap.1 (?_ : v ∈ (ℂ ∙ d).comap b.ideal)
  apply (Submodule.span_le.mpr ?_ : near d ≤ (ℂ ∙ d).comap b.ideal) hv
  rintro _ ⟨P, Q, hp, hq, rfl⟩
  obtain ⟨k, hk⟩ := b.correct_product (errorOp P Q) (Pauli.toMatrix P).mulVecLin
    (Pauli.toMatrix Q).mulVecLin (error_product P Q)
    (fun _ _ => act_mem hp _) (fun _ _ => act_mem hq _)
  rw [SetLike.mem_coe, Submodule.mem_comap]
  exact Submodule.mem_span_singleton.mpr ⟨k, (hk d hd).symm⟩

/-- The two ECs correct an arbitrary pair-gate matrix, retaining all sixteen
matrix-unit terms and their relative phases. -/
theorem Boundary.correct_column (b : Boundary) (i : Wire) (F : Matrix Cell Cell ℂ) :
    ∃ k : ℂ, ∀ d ∈ Encoded, b.ideal (column i F d) = k • d := by
  have term (a z : Cell) := b.correct_product
    (column i (single a.1 z.1 (F a z) ⊗ₖ single a.2 z.2 (1 : ℂ)))
    (Layout.onWire i (single a.1 z.1 (F a z))).val.mulVecLin
    (Layout.onWire i (single a.2 z.2 (1 : ℂ))).val.mulVecLin (column_product i _ _)
    (fun _ _ => local_act_mem (Layout.onWire i _).property _)
    (fun _ _ => local_act_mem (Layout.onWire i _).property _)
  choose k hk using term
  refine ⟨∑ a, ∑ z, k a z, fun d hd => ?_⟩
  rw [column_expansion]
  simp only [LinearMap.sum_apply, map_sum, hk _ _ _ hd, Finset.sum_smul]

noncomputable def sideError (target : Bool) (e : Shift) : EndPair :=
  if target then errorOp 1 e.pauli else errorOp e.pauli 1

noncomputable def Boundary.onSide (b : Boundary) (target : Bool) (c : Circuit) : EndPair :=
  if target then b.run .ideal c else b.run c .ideal

theorem Boundary.side_expansion (b : Boundary) (t : Bool) (c : Circuit) :
    ∃ a : Shift → ℂ, ∀ d ∈ Encoded, b.onSide t c d = ∑ e, a e • sideError t e d := by
  cases t
  · obtain ⟨a, ha⟩ := single_expansion b.control c
    obtain ⟨k, hk⟩ := single_scalar b.target LinearMap.id (fun _ _ => self_mem _)
    refine ⟨fun e => a e * k, fun d hd => ?_⟩
    suffices eq : b.onSide false c d = (∑ e, (a e * k) • sideError false e) d by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using eq
    apply encoded_ext _ _ _ hd
    intro x hx y hy
    simp only [Boundary.onSide, Boundary.run, sideError, Bool.false_eq_true, ite_false,
      blocks_product, ha x hx, LinearMap.sum_apply, LinearMap.smul_apply, error_product]
    rw [show b.target.branch .ideal y = k • y from hk y hy]
    funext s
    simp [tensorBlock, act, Finset.sum_mul, mul_mul_mul_comm]
  · obtain ⟨a, ha⟩ := single_expansion b.target c
    obtain ⟨k, hk⟩ := single_scalar b.control LinearMap.id (fun _ _ => self_mem _)
    refine ⟨fun e => k * a e, fun d hd => ?_⟩
    suffices eq : b.onSide true c d = (∑ e, (k * a e) • sideError true e) d by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using eq
    apply encoded_ext _ _ _ hd
    intro x hx y hy
    simp only [Boundary.onSide, Boundary.run, sideError, ite_true, blocks_product, ha y hy,
      LinearMap.sum_apply, LinearMap.smul_apply, error_product]
    rw [show b.control.branch .ideal x = k • x from hk x hx]
    funext s
    simp [tensorBlock, act, Finset.mul_sum, mul_mul_mul_comm]

theorem side_near (t : Bool) (e : Shift) (d : State) : sideError t e d ∈ near d := by
  cases t
  · exact pair_mem e.property (by simp) _
  · exact pair_mem (by simp) e.property _

/-- A one-block Pauli before the CNOT can reach both output blocks at its original
wire. The copied component has weight at most the initial Pauli's weight. -/
theorem propagated_side (t : Bool) (e : Shift) :
    ∃ P Q : Pauli Wire, P.weight ≤ 1 ∧ Q.weight ≤ 1 ∧
      ∀ d : State, U *ᵥ sideError t e d = errorOp P Q (U *ᵥ d) := by
  obtain ⟨hx, hz⟩ := wt_left_right e.val.1 e.val.2
  cases t
  · refine ⟨e.pauli, Pauli.ofX e.val.1, e.property, hx.trans e.property, fun d => ?_⟩
    simpa [sideError, Shift.pauli, xz] using propagate e.val.1 e.val.2 0 0 d
  · refine ⟨Pauli.ofZ e.val.2, e.pauli, hz.trans e.property, e.property, fun d => ?_⟩
    simpa [sideError, Shift.pauli, xz] using propagate 0 0 e.val.1 e.val.2 d

end Steane713.Syndrome.CNOT
