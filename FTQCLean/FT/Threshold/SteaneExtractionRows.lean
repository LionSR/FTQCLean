/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitClock

/-!
# Pauli insertions at physical syndrome extraction and readout

A fixed Z or X basis row of a Pauli-shifted ket is a translated row with a
unit-modulus coefficient. This identity holds on an entire joint data-candidate
ket. The candidate can be entangled with the data before the read.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)
open scoped Kronecker

namespace Steane713.Syndrome.Extraction

def inBasis : Axis → Pauli Wire → Pauli Wire
  | .bit, P => P
  | .phase, P => PauliAut.transversalH Wire P

noncomputable def basisMap : Axis → EndBlock
  | .bit => .id
  | .phase => H.mulVecLin

noncomputable def coefficient (P : Pauli Wire) (m : Word) : ℂ :=
  Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (m - P.x)).val

@[simp] theorem coefficient_mass (P : Pauli Wire) (m : Word) :
    Complex.normSq (coefficient P m) = 1 := by simp [coefficient, Complex.normSq_mul]

private theorem amplitude (P : Pauli Wire) (v : Ket) (m : Word) :
    act P v m = coefficient P m * v (m - P.x) := by
  change (∑ y, Pauli.toMatrix P m y * v y) = _
  rw [sum_eq_single (m - P.x)]
  · simp [Pauli.toMatrix_apply, coefficient]
  · intro y _ neq
    have no : m ≠ y + P.x := fun same => neq (sub_eq_iff_eq_add.mpr same).symm
    simp [Pauli.toMatrix_apply, no]
  · simp

theorem measured_pauli (a : Axis) (P : Pauli Wire) (v : Ket) (m : Word) :
    basisMap a (act P v) m = coefficient (inBasis a P) m * basisMap a v (m - (inBasis a P).x) := by
  cases a with
  | bit => exact amplitude P v m
  | phase =>
    change (H *ᵥ (Pauli.toMatrix P *ᵥ v)) m = _
    rw [mulVec_mulVec, Clifford.transversalH_mul_toMatrix, ← mulVec_mulVec]
    exact amplitude _ _ m

/-- Contract the physical ancilla register at this raw word. -/
noncomputable def row (a : Axis) (m : Word) : State →ₗ[ℂ] Ket where
  toFun u x := basisMap a (fun y => u (pack x y)) m
  map_add' u v := by
    funext x
    change basisMap a ((fun y => u (pack x y)) + fun y => v (pack x y)) m = _
    rw [map_add]; rfl
  map_smul' c u := by
    funext x
    change basisMap a (c • fun y => u (pack x y)) m = _
    rw [map_smul]; rfl

theorem row_measure (a : Axis) (m : Word) (u : State) : row a m u = measure a m (cells u) := by
  have entry (x y : Word) : Ancilla.read y (cells u) x = u (pack x y) := rfl
  funext x
  simp only [measure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entry]
  cases a <;> simp [row, basisMap, bra, Matrix.mulVec, dotProduct]

theorem row_product (a : Axis) (m : Word) (x y : Ket) :
    row a m (tensorBlock x y) = basisMap a y m • x := by
  funext t
  change basisMap a (x t • y) m = _
  rw [map_smul]
  exact mul_comm ..

theorem row_pair (a : Axis) (m : Word) (D A : Pauli Wire) (u : State) :
    row a m (errorOp D A u) =
      coefficient (inBasis a A) m • act D (row a (m - (inBasis a A).x) u) := by
  apply LinearMap.congr_fun (product_ext ((row a m).comp (errorOp D A))
    ((coefficient (inBasis a A) m) • ((Pauli.toMatrix D).mulVecLin.comp
      (row a (m - (inBasis a A).x)))) _) u
  intro x y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, error_product, row_product, map_smul,
    measured_pauli, smul_smul]
  rfl

/-- The central phase belongs to the physical insertion, before crossing a measurement row. -/
def signed (v : Label) (k : Wire → ZMod 4) : Pauli Wire :=
  { pauli v with phase := ∑ j, k j }

noncomputable def localPauli (v : Label) (k : Wire → ZMod 4) (j : Wire) :=
  Pauli.phaseChar (k j) • localMatrix (v.1 j) (v.2 j)

theorem signed_columns (v : Label) (k : Wire → ZMod 4) :
    piKronecker (localPauli v k) = Pauli.toMatrix (signed v k) := by
  have ph (s : Finset Wire) :
      Pauli.phaseChar (∑ j ∈ s, k j) = ∏ j ∈ s, Pauli.phaseChar (k j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]
  have eq : piKronecker (localPauli v k) = Pauli.phaseChar (∑ j,
      k j) • Pauli.toMatrix (pauli v) := by
    rw [← columns_matrix, ph]
    ext x y
    simp [piKronecker_apply, localPauli, prod_mul_distrib]
  rw [eq]
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, GenPauli.toMatrix_apply, signed]
  rw [show (pauli v).phase = 0 from by simp [pauli, xz], AddChar.map_zero_eq_one, one_mul]
  split <;> simp_all

/-- Seven physical pair Paulis following the seven disjoint extraction CNOTs.
The data and candidate factors at a column share one two-qubit location. -/
noncomputable def pairLayer (d c : Label) (p q : Wire → ZMod 4) :=
  CNOT.reindex (piKronecker (fun j : Wire => localPauli d p j ⊗ₖ localPauli c q j))

theorem pairLayer_eq (d c : Label) (p q : Wire → ZMod 4) :
    (pairLayer d c p q).mulVecLin = errorOp (signed d p) (signed c q) := by
  apply product_ext
  intro x y
  rw [error_product]
  change (CNOT.reindex (piKronecker _) *ᵥ tensorBlock x y) = _
  rw [Ancilla.QIC.onsite_banks, CNOT.reindex, submatrix_mulVec_equiv]
  exact (congrArg (fun u : JointKet => u ∘ CNOT.columns.symm)
    (Ancilla.QIC.banks_product _ _ x y)).trans (by rw [signed_columns, signed_columns]; rfl)

end Steane713.Syndrome.Extraction
