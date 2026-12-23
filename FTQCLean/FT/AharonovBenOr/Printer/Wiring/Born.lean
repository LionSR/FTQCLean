/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Kernels
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayLedger

/-!
# Computational preparation and an arbitrary final statistic
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open SupportedChannel

theorem density_move (x : Wire A Q) (i : A ≃ C) :
    Entrance.density x =
      (Entrance.density (move Q i x)).submatrix (move Q i) (move Q i) := by
  rw [Entrance.density_formula, Entrance.density_formula]
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    loadWord, Matrix.of_apply, (move Q i).injective.eq_iff]

theorem SameChannel.born {k : Device Q A B} {l : Device Q C D}
    {i : A ≃ C} {o : B ≃ D} (h : SameChannel k l i o) (x : Wire A Q)
    {O : Type} [DecidableEq O] (p : Wire B Q → O) (q : Wire D Q → O)
    (he : ∀ y, p y = q (move Q o y)) :
    born p (k.map (Entrance.density x)) = born q (l.map (Entrance.density (move Q i x))) := by
  rw [density_move x i, h]
  funext z
  apply congrArg Complex.re
  unfold mass
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (move Q o) _ _ fun y => ?_
  simp only [he y, Matrix.submatrix_apply]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
