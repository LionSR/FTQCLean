/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.VisibleBank
import FTQCLean.FT.AharonovBenOr.Computation.Book.RepeatedCode

/-!
# Grouping the adjoint of the mathematical comparison
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {v : Script H S S}

def groupedRead (c : Code Q S) (v : Script H S S) (A : Ports) :=
  KrausFamily.pi (fun _ : A => useBlock c v)

theorem grouped_pull (c : Code Q S) (v : Script H S S) (M : Act Q A A) :
    blocks ((compareBlocks c v A).adjoint.map M) =
      (groupedRead c v A).adjoint.map M := by
  have ht := pull_reindex (groupedRead c v A) (collect A S Q) (Equiv.refl _) M
  exact congrArg (blocks (S := S) (B := A) (A := A) (Q := Q)) ht

theorem compare_bank (c : Code Q S) (v : Script H S S) (M : A → Mat Q Q) :
    blocks ((compareBlocks c v A).adjoint.map (bank M)) =
      bank (Q := words S Q) (X := words S Q) (fun i => (useBlock c v).adjoint.map (M i)) := by
  rw [grouped_pull]
  let D := useBlock c v
  change (∑ j : A → D.Index, (Matrix.piKron fun i => D.op (j i))ᴴ *
    Matrix.piKron M * ((Matrix.piKron fun i => D.op (j i))ᴴ)ᴴ) = _
  simp only [Matrix.piKron_conjTranspose, Matrix.piKron_mul]
  exact KrausFamily.sum_piKron (fun i j => (D.op j)ᴴ * M i * ((D.op j)ᴴ)ᴴ)

theorem RecoveryRange.use_one [Nonempty Q] (hr : RecoveryRange c v) :
    (useBlock c v).adjoint.map 1 = 1 := by
  simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
    KrausFamily.isTP_iff_effect_eq_one.mp hr.use_tp

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
