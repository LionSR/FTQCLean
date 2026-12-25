/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneScheduleBranches

/-!
# Pauli-labelled transversal layers

Two binary words specify the ordered one-site X and Z factors at every
column. All amplitudes use the representative XᵃZᵇ, including the sign in
products. A CNOT column carries two such independently specified factors.
-/

open Matrix Finset QuantumCircuit Steane713.Ancilla
open Steane713.Ancilla.QIC
open Steane713.Syndrome.HadamardRect
open scoped Kronecker

namespace Steane713.Syndrome.PauliHistory

abbrev Label := Word × Word

def pauli (v : Label) := xz v.1 v.2

noncomputable def localMatrix (a b : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + a then Pauli.phaseChar (F2.toPhase (b * s)) else 0

/-- The whole Pauli is precisely the tensor product of the prescribed one-site labels. -/
theorem columns_matrix (v : Label) :
    piKronecker (fun i => localMatrix (v.1 i) (v.2 i)) = Pauli.toMatrix (pauli v) := by
  ext t s
  rw [piKronecker_apply, GenPauli.toMatrix_apply]
  simp only [pauli, xz, GenPauli.mul_x, GenPauli.mul_z, GenPauli.ofX_x, GenPauli.ofX_z,
    GenPauli.ofZ_x, GenPauli.ofZ_z, add_zero, zero_add, GenPauli.mul_phase, GenPauli.ofX_phase,
    GenPauli.ofZ_phase, zero_dotProduct, map_zero]
  change (∏ i, if t i = s i + v.1 i then Pauli.phaseChar (F2.toPhase (v.2 i * s i))
    else 0) = if t = s + v.1 then Pauli.phaseChar 0 *
      Pauli.phaseChar (F2.toPhase (v.2 ⬝ᵥ s)) else 0
  rw [prod_ite_zero, AddChar.map_zero_eq_one, one_mul]
  have h : (∀ i ∈ (univ : Finset Wire), t i = s i + v.1 i) ↔ t = s + v.1 := by
    simp only [mem_univ, true_implies]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have sign (u : Finset Wire) :
      Pauli.phaseChar (∑ i ∈ u, F2.toPhase (v.2 i * s i)) =
        ∏ i ∈ u, Pauli.phaseChar (F2.toPhase (v.2 i * s i)) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
  simp only [h, dotProduct, map_sum, sign]

noncomputable def hLayer (v : Label) : Circuit (Geometry.sites Wire) KrausGate
    (fun _ => F2) (fun _ => F2) :=
  Circuit.ofLayer (Layer.ofOnsite fun i =>
    KrausFamily.single (localMatrix (v.1 i) (v.2 i) * Qubit.hadamard))

theorem hLayer_kraus (v : Label) (k : (hLayer v).Index) :
    (hLayer v).kraus KrausGate.ev k = Pauli.toMatrix (pauli v) * H := by
  unfold hLayer at k ⊢
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite, ← columns_matrix]
  exact (piKronecker_mul _ _).symm

noncomputable def cxLayer (v w : Label) := Circuit.ofLayer
  (onsite fun i => (localMatrix (v.1 i) (v.2 i) ⊗ₖ localMatrix (w.1 i) (w.2 i)) * checkCX).layer

theorem cxLayer_kraus (v w : Label) (k : (cxLayer v w).Index) :
    (CNOT.reindex ((cxLayer v w).kraus KrausGate.ev k)).mulVecLin =
      (CNOT.errorOp (pauli v) (pauli w)).comp CNOT.U.mulVecLin := by
  unfold cxLayer at k ⊢
  rw [Circuit.kraus_ofLayer, onsite_kraus, ← piKronecker_mul]
  change (CNOT.reindex (_ * _)).mulVecLin = _
  rw [CNOT.reindex, ← submatrix_mul_equiv _ _ _ CNOT.columns.symm _]
  change (_ * CNOT.reindex (piKronecker fun _ : Wire => checkCX)).mulVecLin = _
  rw [CNOT.ideal_matrix, Matrix.mulVecLin_mul]
  refine congrArg (fun f : CNOT.EndPair => f.comp CNOT.U.mulVecLin) ?_
  apply CNOT.product_ext
  intro x y
  rw [CNOT.error_product]
  change (CNOT.reindex (piKronecker _) *ᵥ GateTeleportation.tensorBlock x y) = _
  rw [onsite_banks, CNOT.reindex, submatrix_mulVec_equiv]
  exact (congrArg (fun d : JointKet => d ∘ CNOT.columns.symm)
    (banks_product _ _ x y)).trans (by rw [columns_matrix, columns_matrix]; rfl)

def residual (v : Label) : Pauli Wire :=
  (representative (syndromeOf (pauli v)))⁻¹ * pauli v

theorem residual_code (v : Label) : residual v ∈ code.normalizer := residual_normalizes _

theorem residual_one (v : Label) (h : (pauli v).weight ≤ 1) : residual v = 1 := by
  obtain ⟨hx,hz⟩ := decode_components h
  simp only [residual, representative, syndromeOf, pauli, xz, GenPauli.mul_x, GenPauli.mul_z,
    GenPauli.ofX_x, GenPauli.ofZ_x, GenPauli.ofX_z, GenPauli.ofZ_z, add_zero, zero_add, hx, hz]
  exact inv_mul_cancel _

/-- Squared mass on the physical computational register. -/
noncomputable def mass {B : Type*} [Fintype B] (v : B → ℂ) : ℝ := ∑ b, Complex.normSq (v b)

theorem mass_unitary {B : Type*} [Fintype B] [DecidableEq B] (U : Matrix B B ℂ)
    (hU : U ∈ Matrix.unitaryGroup B ℂ) (v : B → ℂ) : mass (U *ᵥ v) = mass v := by
  have eq := Matrix.star_mulVec_dotProduct_mulVec_of_isometry
    (Matrix.mem_unitaryGroup_iff'.mp hU) v v
  have re (x : B → ℂ) : (star x ⬝ᵥ x).re = mass x := by
    simp [mass, dotProduct, Complex.mul_re, Complex.normSq_apply]
  exact (re _).symm.trans ((congrArg Complex.re eq).trans (re _))

theorem zeroKet_mass : mass zeroKet = 1 := by
  have eq := congrArg Complex.re zeroKet_norm
  simpa [mass, dotProduct, Complex.mul_re, Complex.normSq_apply] using eq

end Steane713.Syndrome.PauliHistory
