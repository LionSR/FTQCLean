/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneCNOTBlocks

/-!
# One physical layer of seven control-target CNOTs

The QICLean layer uses the two-qubit cell and stabilizer gate from the verified
factory bridge. A fault at a column replaces that column's matrix in the same layer.
-/

open Matrix Finset QuantumCircuit Steane713.Ancilla Steane713.Ancilla.QIC
open GateTeleportation (tensorBlock)
open scoped Kronecker

namespace Steane713.Syndrome.CNOT

def reindex (M : Matrix Joint Joint ℂ) := M.submatrix columns.symm columns.symm

/-- The seven-pair layer in the computational register coordinates of the CSS code. -/
theorem ideal_matrix : reindex (piKronecker fun _ : Wire => checkCX) = U := by
  ext s t
  simp only [reindex, submatrix_apply, piKronecker_apply, checkCX_entry, Clifford.transversalCNOT,
    Matrix.of_apply]
  rw [delta_product]
  congr 1
  apply propext
  constructor
  · intro h
    funext ⟨b, i⟩
    have hx := congrArg Prod.fst (congrFun h i)
    have hz := congrArg Prod.snd (congrFun h i)
    change t (false, i) = s (false, i) at hx
    change t (true, i) = s (true, i) + s (false, i) at hz
    cases b <;> simp [hx, hz, add_assoc, F2.add_self]
  · intro h
    funext i
    apply Prod.ext
    · exact (congrFun h (false, i)).symm
    · have hz := congrFun h (true, i)
      have hx := congrFun h (false, i)
      change s (true, i) = t (true, i) + t (false, i) at hz
      change s (false, i) = t (false, i) at hx
      change t (true, i) = s (true, i) + s (false, i)
      simp [hx, hz, add_assoc, F2.add_self]

inductive Gate
  | ideal
  | fault (i : Wire) (F : Matrix Cell Cell ℂ)

noncomputable def Gate.siteOp : Gate → Wire → Matrix Cell Cell ℂ
  | .ideal, _ => checkCX
  | .fault i F, j => Function.update (fun _ : Wire => 1) i F j * checkCX

noncomputable def Gate.circuit (g : Gate) :=
  QuantumCircuit.Circuit.ofLayer (onsite g.siteOp).layer

noncomputable def Gate.matrix (g : Gate) := reindex (piKronecker g.siteOp)

theorem Gate.kraus_eq (g : Gate) (p : g.circuit.Index) :
    reindex (g.circuit.kraus KrausGate.ev p) = g.matrix := by
  unfold Gate.circuit at p ⊢
  rw [QuantumCircuit.Circuit.kraus_ofLayer, onsite_kraus]
  rfl

@[simp] theorem Gate.matrix_ideal : Gate.ideal.matrix = U := ideal_matrix

/-- A prescribed replacement matrix is allowed, including a singular Kraus operator. -/
theorem arbitrary_replacement (M : Matrix Cell Cell ℂ) :
    (M * checkCX) * checkCX = M := by
  have inv : checkCX * checkCX = 1 := by
    ext p q
    simp only [Matrix.mul_apply, checkCX_entry, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, cx_cx, Matrix.one_apply]
    simp [eq_comm]
  rw [mul_assoc, inv, mul_one]

theorem Gate.siteOp_replacement (i : Wire) (M : Matrix Cell Cell ℂ) :
    (Gate.fault i (M * checkCX)).siteOp i = M := by
  simpa only [Gate.siteOp, Function.update_self] using arbitrary_replacement M

/-- Embed the local fault matrix linearly before expanding its sixteen matrix entries. -/
noncomputable def column (i : Wire) : Matrix Cell Cell ℂ →ₗ[ℂ] EndPair where
  toFun F := (reindex (piKronecker (Function.update (fun _ : Wire => 1) i F))).mulVecLin
  map_add' F G := by
    ext d s
    simp [piKronecker_update_add, reindex]
  map_smul' c F := by
    ext d s
    simp [piKronecker_update_smul_eq_smul, reindex]

theorem Gate.fault_apply (i : Wire) (F : Matrix Cell Cell ℂ) (d : State) :
    (Gate.fault i F).matrix *ᵥ d = column i F (U *ᵥ d) := by
  rw [← ideal_matrix]
  change (reindex (piKronecker fun j => _ * checkCX)) *ᵥ d =
    (reindex (piKronecker (Function.update (fun _ : Wire => 1) i F))) *ᵥ (_ *ᵥ d)
  rw [← piKronecker_mul, mulVec_mulVec]
  simp only [reindex, submatrix_mul_equiv]

theorem column_product (i : Wire) (A B : Matrix F2 F2 ℂ) (x y : Ket) :
    column i (A ⊗ₖ B) (tensorBlock x y) =
      tensorBlock ((Layout.onWire i A).val *ᵥ x) ((Layout.onWire i B).val *ᵥ y) := by
  let K (M : Matrix F2 F2 ℂ) := Function.update (fun _ : Wire => (1 : Matrix F2 F2 ℂ)) i M
  have factors : Function.update (fun _ : Wire => (1 : Matrix Cell Cell ℂ)) i (A ⊗ₖ B) =
      fun j => K A j ⊗ₖ K B j := by
    funext j
    by_cases h : j = i <;> simp [K, h, Function.update_of_ne]
  change reindex (piKronecker _) *ᵥ _ = _
  rw [factors, onsite_banks, reindex, submatrix_mulVec_equiv,
    show (Layout.onWire i A).val = piKronecker (K A) from Qubit.onSite_eq_piKronecker i A,
    show (Layout.onWire i B).val = piKronecker (K B) from Qubit.onSite_eq_piKronecker i B]
  exact congrArg (fun v : JointKet => v ∘ columns.symm) (banks_product _ _ x y)

/-- The factorization into the same wire on both blocks holds as an operator
identity on the entire physical register. -/
theorem column_kron (i : Wire) (A B : Matrix F2 F2 ℂ) :
    column i (A ⊗ₖ B) =
      blocks (Layout.onWire i A).val.mulVecLin (Layout.onWire i B).val.mulVecLin := by
  apply product_ext
  intro x y
  rw [blocks_product, column_product]
  rfl

/-- Expand an arbitrary two-qubit Kraus matrix as sixteen products of one-qubit
matrix units. The physical matrix elements, including their phases, are retained. -/
theorem column_expansion (i : Wire) (F : Matrix Cell Cell ℂ) :
    column i F = ∑ a : Cell, ∑ b : Cell,
      column i (single a.1 b.1 (F a b) ⊗ₖ single a.2 b.2 (1 : ℂ)) := by
  conv_lhs => rw [matrix_eq_sum_single F]
  simp [single_kronecker_single, map_sum]

end Steane713.Syndrome.CNOT
