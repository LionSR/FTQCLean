/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialInterpolation

/-!
# Ideal open–interpolate–close degree reduction

For each source coordinate, open it into the corresponding ancillary
column, add the weighted interpolation of each row into the target,
and close the columns. The basis transformation is reversible and
returns the ancillary words exactly, while shifting the logical label
of the target. Noise at opening and closing is not covered here.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Open a source coordinate by adding it into every wire in its column. -/
def openColumns (source : I → K) (ancilla : J → I → K) : J → I → K :=
  fun i j => ancilla i j + source j

/-- Undo the coherent opening with the unchanged source data. -/
def closeColumns (source : I → K) (ancilla : J → I → K) : J → I → K :=
  fun i j => ancilla i j - source j

omit [Fintype I] [DecidableEq I] in
theorem close_open (s : I → K) (a : J → I → K) :
    closeColumns s (openColumns s a) = a := by
  funext i j
  exact add_sub_cancel_right (a i j) (s j)

/-- Add a weighted row sum into each target coordinate. -/
def rowAdd (c : I → K) (rows : J → I → K) (t : J → K) : J → K :=
  fun i => t i + ∑ j, c j * rows i j

/-- Physical labels of the three registers, with source unchanged. -/
abbrev ReductionBasis (K I J : Type) := (I → K) × (J → I → K) × (J → K)

/-- The ideal open–interpolate–close transformation is a permutation,
including on input strings outside the code. -/
noncomputable def degreeReductionPerm (c : I → K) :
    ReductionBasis K I J ≃ ReductionBasis K I J where
  toFun := fun (s, a, t) =>
    (s, closeColumns s (openColumns s a), rowAdd c (openColumns s a) t)
  invFun := fun (s, a, t) =>
    (s, a, fun i => t i - ∑ j, c j * openColumns s a i j)
  left_inv := by
    rintro ⟨s, a, t⟩
    simp [close_open, rowAdd]
  right_inv := by
    rintro ⟨s, a, t⟩
    simp only [close_open, Prod.mk.injEq, true_and]
    funext i
    exact sub_add_cancel (t i) _

/-- Polynomial describing the retained target after the coherent row
operation. The zero-coefficient label of the source is added as a
constant rather than importing its potentially high degree. -/
noncomputable def reducedTarget (α : I → K) (source target : K[X])
    (ancilla : I → K[X]) : K[X] :=
  target + (∑ j, C (zeroWeight α j) * ancilla j) + C (source.eval 0)

theorem reducedTarget_degree (α : I → K) (source target : K[X])
    (ancilla : I → K[X]) {d : Nat} (ht : target.natDegree ≤ d)
    (ha : ∀ j, (ancilla j).natDegree ≤ d) :
    (reducedTarget α source target ancilla).natDegree ≤ d := by
  unfold reducedTarget
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le ht
    exact natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_C_mul_le _ _).trans (ha j))
  · simp

theorem reducedTarget_eval_zero (α : I → K) (source target : K[X])
    (ancilla : I → K[X]) (ha : ∀ j, (ancilla j).eval 0 = 0) :
    (reducedTarget α source target ancilla).eval 0 = target.eval 0 + source.eval 0 := by
  simp [reducedTarget, eval_finsetSum, ha]

/-- Ideal action on a source word, a family of opening columns, and a
target word. This is the row algebra of §5.3 in the preprint. -/
theorem degreeReductionPerm_eval (α : I → K) (hα : Function.Injective α)
    (β : J → K) (f g : K[X]) (a : I → K[X]) (hf : f.degree < Fintype.card I) :
    degreeReductionPerm (J := J) (zeroWeight α)
      (fun j => f.eval (α j), fun i j => (a j).eval (β i), fun i => g.eval (β i)) =
    (fun j => f.eval (α j), fun i j => (a j).eval (β i),
      fun i => (reducedTarget α f g a).eval (β i)) := by
  simp only [degreeReductionPerm, Equiv.coe_fn_mk, close_open, Prod.mk.injEq, true_and]
  funext i
  simp only [rowAdd, openColumns, reducedTarget, eval_add, eval_C, eval_finsetSum, eval_mul]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, sum_zeroWeight_eval α hα f hf, add_assoc]

end FTQCLean.AharonovBenOr
