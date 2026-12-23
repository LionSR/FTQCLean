/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Unique
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.NamesOrder
import FTQCLean.FT.AharonovBenOr.Network.Induction.Marginal

/-!
# Single-tick channel entries factor over disjoint gates

An entry has two input and two output assignments. Keeping the off-diagonal
entries lets us compose through arbitrary entangled intermediate states.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def component (k : Device Q A B) (a b : Wire A Q) (x y : Wire B Q) :=
  k.map (Matrix.single a b 1) x y

theorem component_move (k : Device Q A B) (i : C ≃ A) (o : D ≃ B)
    (a b : Wire C Q) (x y : Wire D Q) :
    component (k.reindex (move Q i) (move Q o)) a b x y =
      component k (move Q i a) (move Q i b) (move Q o x) (move Q o y) := by
  rw [component, component, KrausFamily.map_matrixUnit_apply, KrausFamily.map_matrixUnit_apply]
  rfl

theorem component_tensor (k : Device Q A B) (l : Device Q C D)
    (a b : Wire (side A C) Q) (x y : Wire (side B D) Q) :
    component (tensorDevice k l) a b x y =
      component k (fun i => a (.inl i)) (fun i => b (.inl i))
          (fun i => x (.inl i)) (fun i => y (.inl i)) *
        component l (fun i => a (.inr i)) (fun i => b (.inr i))
          (fun i => x (.inr i)) (fun i => y (.inr i)) := by
  unfold component
  simp_rw [KrausFamily.map_matrixUnit_apply]
  change (∑ p : k.Index × l.Index,
    (k.op p.1 (fun i => x (.inl i)) (fun i => a (.inl i)) *
      l.op p.2 (fun i => x (.inr i)) (fun i => a (.inr i))) *
    star (k.op p.1 (fun i => y (.inl i)) (fun i => b (.inl i)) *
      l.op p.2 (fun i => y (.inr i)) (fun i => b (.inr i)))) = _
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_mul]
  ring

variable {k : Device Q A B} {l : Device Q C D} {i : A ≃ C} {o : B ≃ D}

def SameChannel (k : Device Q A B) (l : Device Q C D) (i : A ≃ C) (o : B ≃ D) :=
  ∀ M : Act Q C C,
    k.map (M.submatrix (move Q i) (move Q i)) = (l.map M).submatrix (move Q o) (move Q o)

theorem SameChannel.of_components
    (h : ∀ a b x y, component k a b x y =
      component l (move Q i a) (move Q i b) (move Q o x) (move Q o y)) :
    SameChannel k l i o := by
  have eq : k.map = (l.reindex (move Q i) (move Q o)).map := by
    apply LinearMap.ext
    intro M
    rw [Matrix.matrix_eq_sum_single M, map_sum, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum]
    refine sum_congr rfl fun b _ => ?_
    have hs : Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul]
    exact congrArg (fun N : Act Q B B => M a b • N)
      (Matrix.ext fun x y => (h a b x y).trans (component_move l i o a b x y).symm)
  intro M
  rw [eq, KrausFamily.map_apply, KrausFamily.map_apply, Matrix.submatrix_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [KrausFamily.reindex_op, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem SameChannel.seq {u : Device Q B S} {v : Device Q D T} {p : S ≃ T}
    (h : SameChannel k l i o) (g : SameChannel u v o p) :
    SameChannel (u.comp k) (v.comp l) i p := by
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_comp, h, g]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
