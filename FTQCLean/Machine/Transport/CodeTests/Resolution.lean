/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Observables

/-!
# Resolving a discarded register

The computational basis on the discarded atoms resolves the identity
on the physical register. A classical weight on that basis can therefore
be pulled back as a quantum observable before discarding the atoms.
-/

open Matrix Finset

namespace AtomArray.Transport

variable {δ A : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

local notation "D" => δ → F2
local notation "H" => A → F2

/-- The word of discarded bits and the data word specify an array word. -/
noncomputable def fillEquiv (f : δ ↪ A) : Outside f × D ≃ H where
  toFun p := fill f (pad f p.1) p.2
  invFun y := (fun i => y i.val, y ∘ f)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => fill_apply f _ _ i)
    change fill f (pad f p.1) p.2 i.val = p.1 i
    rw [fill_outside _ _ _ i.property, pad, dite_eq_left i.property]
  right_inv y := by
    funext i
    by_cases hi : i ∈ univ.map f
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact fill_apply f _ _ _
    change fill f (pad f (fun j => y j.val)) (y ∘ f) i = y i
    rw [fill_outside _ _ _ hi, pad, dite_eq_left hi]

theorem resolve_identity (f : δ ↪ A) :
    ∑ b, initAncilla f (pad f b) * (initAncilla f (pad f b))ᴴ = 1 := by
  ext x y
  let F := fun u => (1 : Matrix H H ℂ) x u * (1 : Matrix H H ℂ)ᴴ u y
  have hs := (fillEquiv f).sum_comp F
  rw [Fintype.sum_prod_type] at hs
  rw [Matrix.sum_apply]
  simp only [initAncilla, Matrix.mul_apply, conjTranspose_submatrix, submatrix_apply, id_eq]
  refine hs.trans ?_
  change ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ) x y = _
  rw [conjTranspose_one, Matrix.one_mul]

omit [Fintype δ] [DecidableEq δ] in
theorem dataOp_factor (g f : δ ↪ A) (a b : H) (K : Matrix H H ℂ) :
    dataOp K g f a b = (initAncilla f b)ᴴ * (K * initAncilla g a) := by
  rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose ((initAncilla f b)ᴴ * K),
    conjTranspose_mul, conjTranspose_conjTranspose, mul_initAncilla, conjTranspose_submatrix,
    conjTranspose_conjTranspose]
  rw [initAncilla, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  rfl

theorem resolve_observable (g f : δ ↪ A) (a : H) (K : Matrix H H ℂ)
    {Y : Matrix H H ℂ} {P : Matrix D D ℂ} {w : Outside f → ℂ}
    (hw : ∀ b, Y * initAncilla f (pad f b) = w b • (initAncilla f (pad f b) * P)) :
    (∑ b, w b • ((dataOp K g f a (pad f b))ᴴ * P * dataOp K g f a (pad f b))) =
      (initAncilla g a)ᴴ * (Kᴴ * Y * K) * initAncilla g a := by
  let U := K * initAncilla g a
  let J := fun b => initAncilla f (pad f b)
  calc
    _ = ∑ b, Uᴴ * (Y * J b * (J b)ᴴ) * U := by
      refine sum_congr rfl fun b _ => ?_
      simp only [dataOp_factor, J, U, hw, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      simp only [J, Matrix.mul_assoc Y]
      rw [← Matrix.mul_sum, resolve_identity, Matrix.mul_one]
      simp only [U, conjTranspose_mul, Matrix.mul_assoc]

end AtomArray.Transport
