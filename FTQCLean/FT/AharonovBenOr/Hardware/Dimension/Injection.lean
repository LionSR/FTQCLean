/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Selection

/-!
# The valid subspace inside a guarded fault path

The opposite inclusion is useful for a different reason. A physical
output position freely changed by a path must also be freely changeable
before the dimension change.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Adapter

variable (a : Adapter Q T)

def put (A : Ports) := bank (fun _ : A => Matrix.basisInclusion a.embed)

def take (A : Ports) := bank (fun _ : A => (Matrix.basisInclusion a.embed)ᴴ)

theorem retract (A : Ports) : a.take A * a.put A = 1 := by
  have he : (Matrix.basisInclusion a.embed)ᴴ * Matrix.basisInclusion a.embed = 1 :=
    Matrix.basisInclusion_isIsometry _
  rw [take, put, bank_mul]
  simp only [he, bank_one]

def inject : Act Q B A →ₗ[ℂ] Act T B A where
  toFun M := a.put B * M * a.take A
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem inject_mul (M : Act Q C B) (N : Act Q B A) :
    a.inject (M * N) = a.inject M * a.inject N := by
  change a.put C * (M * N) * a.take A =
    a.put C * M * a.take B * (a.put B * N * a.take A)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (a.take B) (a.put B), a.retract, Matrix.one_mul]

theorem inject_beside (M : Act Q B A) (N : Act Q D C) :
    a.inject (beside M N) = beside (a.inject M) (a.inject N) := by
  change a.put _ * beside M N * a.take _ = beside (a.put _ * M * a.take _)
    (a.put _ * N * a.take _)
  rw [put, take, bank_side, bank_side, beside_mul, beside_mul]
  rfl

theorem inject_rename (e : D ≃ B) (d : C ≃ A) (M : Act Q B A) :
    a.inject (rename e d M) = rename e d (a.inject M) := by
  change a.put D * rename e d M * a.take C = rename e d (a.put B * M * a.take A)
  rw [← rename_mul e d d, ← rename_mul e e d]
  simp only [put, take, rename_bank]

theorem inject_gate (g : G.Symbol) {M : Act Q (G.output g) (G.input g)}
    (h : M ∈ alphabetSpace G g) : a.inject M ∈ alphabetSpace (G.guard a) g := by
  suffices alphabetSpace G g ≤ (alphabetSpace (G.guard a) g).comap a.inject from this h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨((), j, fun _ => Sum.inl ()), ?_⟩
  change Matrix.basisInclusion (a.inclusion (G.output g)) * ((G.gate g).op j *
    a.take _) = a.put _ * (G.gate g).op j * a.take _
  rw [a.inclusion_bank, ← Matrix.mul_assoc]
  rfl

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
