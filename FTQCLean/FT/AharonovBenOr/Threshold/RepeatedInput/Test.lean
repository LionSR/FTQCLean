/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Lift
import FTQCLean.FT.AharonovBenOr.Network.Basis.Readout
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Grid

/-!
# The measured diagonal functional on a basis input

The classical probability is one diagonal entry of a pullback.
This description commutes with both grouping the register and
recovering a leaked symbol.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open SupportedChannel

namespace Point

variable [DecidableEq O]

def outcome (x : Wire A Q) (f : Wire B Q → O) (L : Pull Q A B) (z : O) :=
  (L (test f z) x x).re

local instance rcEmpty : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

theorem prepared (x : Wire A Q) (M : Act Q A A) (i j : Wire start Q) :
    (Entrance.prepare x).adjoint.map M i j = M x x := by
  change (KrausFamily.single (loadWord x)ᴴ).map M i j = _
  rw [KrausFamily.map_single, Matrix.conjTranspose_conjTranspose]
  simp [Matrix.mul_apply, loadWord]

theorem observed (x : Wire A Q) (f : Wire B Q → O) (K : Device Q A B) :
    born f (K.map (Entrance.density x)) = outcome x f K.adjoint.map := by
  funext z
  rw [born, Terminal.Records.mass_at, Entrance.density,
    (Entrance.prepare x).trace_map_mul, Matrix.one_mul, Matrix.trace, Fintype.sum_unique]
  exact congrArg Complex.re (prepared x _ _ _)

theorem grouped (x : Wire A (words S Q)) (f : Wire B (words S Q) → O)
    (M : Pull Q (grid A S) (grid B S)) :
    outcome ((collect A S Q).symm x) (f ∘ collect B S Q) M = outcome x f (gather M) := by
  have he (z) : test (f ∘ collect B S Q) z =
      (test f z).submatrix (collect B S Q) (collect B S Q) := by
    ext i j
    simp [test, Matrix.diagonal_apply]
  funext z
  rw [outcome, he, outcome, gather_apply]
  rfl

end Point

namespace Adapter

variable (a : Adapter Q T) [DecidableEq O]

theorem unpack_test (f : Wire B Q → O) (z : O) :
    (a.unpack B).adjoint.map (test f z) = test (f ∘ a.output) z := by
  ext x y
  rw [a.unpack_pull]
  by_cases he : x = y
  · subst y
    simp [test]
  rw [test, test, Matrix.diagonal_apply_ne _ he]
  split
  · rename_i ht
    have hn : a.output x ≠ a.output y :=
      fun ho => he (funext fun i => a.unique (congrFun ht i) (congrFun ho i))
    exact Matrix.diagonal_apply_ne _ hn
  rfl

theorem lower_point (x : Wire A Q) (f : Wire B Q → O) (L : Pull T A B) :
    Point.outcome x f (a.lowerPull L) = Point.outcome (a.input x) (f ∘ a.output) L := by
  funext z
  rw [Point.outcome, a.lowerPull_apply, a.pack_pull, a.unpack_test]
  rfl

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
