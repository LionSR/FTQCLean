/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneBarePauli

/-! # The decoded two-qubit program

Each bare instruction performs the ordinary H or CNOT and then the indicated
local Pauli. The encoding intertwines entire amplitude vectors, so the same
program works on every slice of a reference-entangled input. -/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)
open scoped Kronecker

namespace Steane713.Syndrome.Bare

inductive Gate
  | h (bank : Bool) (P : Label)
  | cx (P Q : Label)

def lower : Logical → Gate
  | .h b N => .h b (project N)
  | .cx N M => .cx (project N) (project M)

def flip (b : Bits) : Bits := (b.1, b.2 + b.1)

/-- Computational-basis controlled addition from the first bit to the second. -/
def cxMatrix : Matrix Bits Bits ℂ := Matrix.of fun c b => if c = flip b then 1 else 0

noncomputable def Gate.matrix : Gate → Matrix Bits Bits ℂ
  | .h false P => (Bare.matrix P * Qubit.hadamard) ⊗ₖ 1
  | .h true P => 1 ⊗ₖ (Bare.matrix P * Qubit.hadamard)
  | .cx P Q => (Bare.matrix P ⊗ₖ Bare.matrix Q) * cxMatrix

private def Columns {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℂ V]
    (e : ι → V) (A : V →ₗ[ℂ] V) (M : Matrix ι ι ℂ) :=
  ∀ b, A (e b) = ∑ c, M c b • e c

private theorem columns_id {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid V]
    [Module ℂ V] (e : ι → V) : Columns e LinearMap.id 1 := by
  intro b
  simp [Matrix.one_apply, ite_smul]

private theorem columns_comp {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℂ V]
    {e : ι → V} {A B : V →ₗ[ℂ] V} {M N : Matrix ι ι ℂ}
    (ha : Columns e A M) (hb : Columns e B N) : Columns e (B.comp A) (N * M) := by
  intro b
  unfold Columns at ha hb
  simp only [LinearMap.comp_apply, ha, map_sum, map_smul, hb, smul_sum, smul_smul,
    Matrix.mul_apply, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

private theorem sum_bits {V : Type*} [AddCommMonoid V] (f : F2 → V) : ∑ b, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem h_columns : Columns bitKet H.mulVecLin Qubit.hadamard := by
  intro b
  change H *ᵥ _ = _
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [h_zero, sum_bits]
    simp [Qubit.hadamard, smul_add]
  · rw [h_one, sum_bits]
    simp [Qubit.hadamard, sub_eq_add_neg, show (1 : F2).val = 1 from rfl]

theorem hadamard_column (b : F2) : H *ᵥ bitKet b = ∑ c, Qubit.hadamard c b • bitKet c :=
  h_columns b

private theorem normal_columns (N : Normal) :
    Columns bitKet (Pauli.toMatrix N.val).mulVecLin (matrix (project N)) := normal_column N

private theorem product_columns {A B : EndBlock} {M N : Matrix F2 F2 ℂ}
    (ha : Columns bitKet A M) (hb : Columns bitKet B N) :
    Columns basisPair (blocks A B) (M ⊗ₖ N) := by
  rintro ⟨a,b⟩
  rw [basisPair, blocks_product, ha, hb]
  funext s
  simp only [tensorBlock, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, basisPair, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem cx_columns : Columns basisPair U.mulVecLin cxMatrix := by
  rintro ⟨a,b⟩
  change U *ᵥ _ = _
  rw [cnot_basis, sum_eq_single (a,b+a)]
  · simp [cxMatrix, flip]
  · intro c _ neq
    simp [cxMatrix, flip, neq]
  · simp

private theorem gate_columns (g : Logical) : Columns basisPair g.run (lower g).matrix := by
  cases g with
  | h b N =>
    cases b
    · exact product_columns (columns_comp h_columns (normal_columns N)) (columns_id _)
    · exact product_columns (columns_id _) (columns_comp h_columns (normal_columns N))
  | cx N M =>
    have eq : errorOp N.val M.val =
        blocks (Pauli.toMatrix N.val).mulVecLin (Pauli.toMatrix M.val).mulVecLin := by
      apply product_ext
      intro x y
      rw [error_product, blocks_product]
      rfl
    simpa only [Logical.run, lower, Gate.matrix, eq] using
      columns_comp cx_columns (product_columns (normal_columns N) (normal_columns M))

noncomputable def run : List Gate → (Bits → ℂ) → (Bits → ℂ)
  | [], z => z
  | g :: gs, z => run gs (g.matrix *ᵥ z)

theorem gate_transfer (g : Logical) (z : Bits → ℂ) :
    g.run (pairKet z) = pairKet ((lower g).matrix *ᵥ z) := by
  simp only [pairKet, map_sum, map_smul, gate_columns g _, smul_sum, smul_smul, mulVec,
    dotProduct, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

theorem program_transfer (gs : List Logical) (z : Bits → ℂ) :
    runLogic gs (pairKet z) = pairKet (run (gs.map lower) z) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    change runLogic gs (g.run (pairKet z)) = _
    rw [gate_transfer, ih]
    rfl

end Steane713.Syndrome.Bare
