/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Grid
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerComparison

/-!
# Regrouping a faulty implementation

The same replacement on the entire digit register is allowed to couple
all digits. Neither an extra small-rate hypothesis nor any independence
within that register is needed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {L : Alphabet (words S Q)}

def regroup (N : Device Q (grid A S) (grid B S)) : Device (words S Q) A B :=
  N.reindex (collect A S Q).symm (collect B S Q).symm

theorem regroup_gate (g : L.Symbol) : regroup (L.unroll.gate g) = L.gate g := rfl

theorem regroup_comp (M : Device Q (grid B S) (grid C S))
    (N : Device Q (grid A S) (grid B S)) :
    regroup (M.comp N) = (regroup M).comp (regroup N) := by
  unfold regroup KrausFamily.comp KrausFamily.reindex
  congr 1
  funext i
  exact blocks_mul _ _

def Hardware.grouped (d : Hardware L.unroll J) : Hardware L J where
  replace j g := regroup (d.replace j g)
  complete j g := (d.complete j g).reindex _ _

theorem Net.unroll_run (u : Net L J A B) (h : J → Bool) (d : Hardware L.unroll J) :
    regroup (u.unroll.run h d) = u.run h d.grouped := by
  induction u with
  | gate j g =>
    change regroup (if h j then d.replace j g else L.unroll.gate g) =
      if h j then d.grouped.replace j g else L.gate g
    cases h j <;> rfl
  | thenDo u v hu hv => rw [unroll, run, run, regroup_comp, hu, hv]
  | both u v hu hv =>
    rw [unroll, run, run, run, ← hu, ← hv]
    rfl
  | wires u i o hu =>
    rw [unroll, run, run, ← hu]
    rfl

theorem regroup_apply (M : Device Q (grid A S) (grid B S)) (X : Act (words S Q) A A) :
    (regroup M).map X =
      blocks (M.map (X.submatrix (collect A S Q) (collect A S Q))) := by
  have he : X = blocks (X.submatrix (collect A S Q) (collect A S Q)) := rfl
  conv => lhs; rw [he]
  ext x y
  simp only [regroup, blocks, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]

theorem Hardware.Close.grouped {d : Hardware L.unroll J} (hd : d.Close η) (hη : 0 ≤ η) :
    d.grouped.Close η := by
  intro i g
  have he := (hd i g).route (collect (L.input g) S Q).symm (collect (L.output g) S Q).symm hη
  rw [← regroup_gate (L := L) g]
  suffices (d.grouped.replace i g).map - (regroup (L.unroll.gate g)).map =
      (rebase (collect (L.output g) S Q).symm (collect (L.output g) S Q).symm).comp
        (((d.replace i g).map - (L.unroll.gate g).map).comp
          (rebase (collect (L.input g) S Q) (collect (L.input g) S Q))) by rwa [this]
  apply LinearMap.ext
  intro X
  change (regroup (d.replace i g)).map X - (regroup (L.unroll.gate g)).map X = _
  rw [regroup_apply (A := L.input g) (B := L.output g) (d.replace i g) X,
    regroup_apply (A := L.input g) (B := L.output g) (L.unroll.gate g) X]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction
