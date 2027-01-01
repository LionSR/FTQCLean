/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Gadget

/-!
# Encoding an arbitrary logical input with one work patch

Patch zero starts in encoded zero. The remaining patches carry the input
in the product logical basis. Orthogonality gives an isometry, including
for superpositions entangling all data qubits.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Logical

variable {n m : ℕ}

abbrev Bits (n : ℕ) := Fin n → F2
abbrev State (n : ℕ) := Bits n → ℂ

def extend (x : Bits n) : Bits (n + 1) := Fin.cons 0 x

@[simp] theorem extend_zero (x : Bits n) : extend x 0 = 0 := by simp [extend]
@[simp] theorem extend_succ (x : Bits n) (i : Fin n) : extend x i.succ = x i := by simp [extend]

theorem extend_injective : Function.Injective (@extend n) := by
  intro x y h
  funext i
  simpa using congrFun h i.succ

noncomputable def basis (m : ℕ) (x : Bits n) (u : SurfReg n m) : ℂ :=
  ∏ i, (surfaceLogicalBlock m).ket (x i) (getP i u)

private def flatten (n m : ℕ) : (Fin n → PatchWord m) ≃ SurfReg n m where
  toFun f := fun q => f q.1 q.2
  invFun u := fun i => getP i u
  left_inv _ := rfl
  right_inv _ := rfl

theorem basis_inner (m : ℕ) (x y : Bits n) :
    star (basis m x) ⬝ᵥ basis m y = if x = y then 1 else 0 := by
  let B := surfaceLogicalBlock m
  let f := fun i w => star (B.ket (x i) w) * B.ket (y i) w
  have hf (i : Fin n) : ∑ w, f i w = if x i = y i then 1 else 0 :=
    B.star_ket_dotProduct (x i) (y i)
  have h : star (basis m x) ⬝ᵥ basis m y = ∏ i, ∑ w, f i w := by
    rw [dotProduct, ← (flatten n m).sum_comp, Fintype.prod_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Pi.star_apply, basis, basis, star_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [h]
  simp_rw [hf]
  by_cases he : x = y
  · simp [he]
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

noncomputable def encoder (n m : ℕ) : Matrix (SurfReg (n + 1) m) (Bits n) ℂ :=
  Matrix.of fun u x => basis m (extend x) u

noncomputable def encode (m : ℕ) (ψ : State n) := encoder n m *ᵥ ψ

theorem encode_sum (m : ℕ) (ψ : State n) :
    encode m ψ = ∑ x, ψ x • basis m (extend x) := by
  funext u
  simp only [encode, encoder, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem encoder_isometry (n m : ℕ) : (encoder n m)ᴴ * encoder n m = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact (basis_inner m (extend x) (extend y)).trans (by simp only [extend_injective.eq_iff])

theorem encode_mass (m : ℕ) (ψ : State n) : mass (encode m ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [encode, mass_complex, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, encoder_isometry, Matrix.one_mulVec]

noncomputable def rest (i : Fin n) (x : Bits n) (u : SurfReg n m) :=
  ∏ j ∈ univ.erase i, (surfaceLogicalBlock m).ket (x j) (getP j u)

theorem basis_at (i : Fin n) (x : Bits n) (u : SurfReg n m) :
    basis m x u = (surfaceLogicalBlock m).ket (x i) (getP i u) * rest i x u :=
  (Finset.mul_prod_erase univ _ (mem_univ i)).symm

theorem patch_basis (i : Fin n) (A : Matrix (PatchWord m) (PatchWord m) ℂ)
    (x : Bits n) (u : SurfReg n m) :
    (onPatch i A *ᵥ basis m x) u =
      (A *ᵥ (surfaceLogicalBlock m).ket (x i)) (getP i u) * rest i x u := by
  have hr (w : PatchWord m) : rest i x (setP i u w) = rest i x u :=
    prod_congr rfl fun j hj => by rw [getP_setP_ne (ne_of_mem_erase hj)]
  rw [onPatch_mulVec]
  simp only [basis_at i, getP_setP, hr, ← mul_assoc, ← Finset.sum_mul]
  rfl

theorem basis_update (i : Fin n) (x : Bits n) (b : F2) (u : SurfReg (n + 1) m) :
    basis m (extend (Function.update x i b)) u =
      (surfaceLogicalBlock m).ket b (getP i.succ u) * rest i.succ (extend x) u := by
  rw [basis_at i.succ, extend_succ, Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hne := ne_of_mem_erase hj
  cases j using Fin.cases with
  | zero => simp
  | succ j => rw [extend_succ, extend_succ, Function.update_of_ne (by simpa using hne)]

theorem basis_mem (m : ℕ) (x : Bits n) : basis m x ∈ surfRegCode n m := by
  intro i g hg
  funext u
  rw [patch_basis, basis_at i]
  exact congrArg (· * rest i x u) (congrFun (StabCode.mem_codeSpace.mp
    ((surfaceLogicalBlock m).ket_mem_codeSpace (x i)) g hg) _)

theorem encode_mem (m : ℕ) (ψ : State n) : encode m ψ ∈ surfRegCode (n + 1) m := by
  rw [encode_sum]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (basis_mem _ _)

theorem basis_clean (m : ℕ) (x : Bits n) : Clean 0 (basis m (extend x)) := by
  intro z
  funext u
  rw [Readout.ideal, patch_basis, extend_zero, Readout.replace, vecMulVec_single_mulVec,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, basis_at 0, extend_zero,
    Target.ket, mul_assoc]

theorem encode_clean (m : ℕ) (ψ : State n) : Clean 0 (encode m ψ) := by
  intro z
  rw [encode_sum, Matrix.mulVec_sum, Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_smul, basis_clean m x z, smul_comm]

end LatticeSurgery.Seam.Parallel.Register.Logical
