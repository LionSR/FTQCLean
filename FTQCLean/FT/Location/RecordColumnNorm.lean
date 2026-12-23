/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Whole-column bounds for finite classical records

One input history may yield several output histories. The norm budget
must charge their sum, rather than the largest individual outcome.
The input and output block types may differ and may contain a reference.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.RecordColumnNorm

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {X : I → Type} {Y : J → Type} {Z : K → Type}
  [∀ i, SeminormedAddCommGroup (X i)] [∀ j, SeminormedAddCommGroup (Y j)]
  [∀ k, SeminormedAddCommGroup (Z k)]

/-- Feed all input records into their respective instrument columns
and add contributions to each matching output record. -/
def run (M : ∀ j i, X i →+ Y j) (x : ∀ i, X i) (j : J) : Y j :=
  ∑ i, M j i (x i)

/-- The norm budget for a whole recorded outcome column, for arbitrary input
in that record block. -/
def ColumnBound (M : ∀ j i, X i →+ Y j) (c : ℝ) : Prop :=
  ∀ i (x : X i), ∑ j, ‖M j i x‖ ≤ c * ‖x‖

/-- A bound on every whole column is exactly the induced bound for the
sum of the record-block norms. One-record inputs prove necessity. -/
theorem columnBound_iff (M : ∀ j i, X i →+ Y j) (c : ℝ) :
    ColumnBound M c ↔ ∀ x, ∑ j, ‖run M x j‖ ≤ c * ∑ i, ‖x i‖ := by
  classical
  constructor
  · intro h x
    calc
      (∑ j, ‖run M x j‖) ≤ ∑ j, ∑ i, ‖M j i (x i)‖ :=
        sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ i, ∑ j, ‖M j i (x i)‖ := sum_comm
      _ ≤ ∑ i, c * ‖x i‖ := sum_le_sum fun i _ => h i (x i)
      _ = c * ∑ i, ‖x i‖ := (mul_sum _ _ _).symm
  · intro h i x
    let a (k : I) : X k := if hki : k = i then hki.symm ▸ x else 0
    have hai : a i = x := by simp [a]
    have hne (k : I) (hk : k ≠ i) : a k = 0 := by simp [a, hk]
    have hr (j : J) : run M a j = M j i x := by
      unfold run
      rw [sum_eq_single i, hai]
      · intro k _ hk
        rw [hne k hk, map_zero]
      · simp
    have ha : (∑ k, ‖a k‖) = ‖x‖ := by
      rw [sum_eq_single i, hai]
      · intro k _ hk
        rw [hne k hk, norm_zero]
      · simp
    simpa only [hr, ha] using h a

/-- Two successive instruments may change the record type. The
intermediate record is summed only after it has selected the second
column. -/
def compose (N : ∀ k j, Y j →+ Z k) (M : ∀ j i, X i →+ Y j) :
    ∀ k i, X i →+ Z k := fun k i => ∑ j, (N k j).comp (M j i)

omit [Fintype I] [Fintype K] in
private theorem compose_apply
    (N : ∀ k j, Y j →+ Z k) (M : ∀ j i, X i →+ Y j)
    (k : K) (i : I) (x : X i) :
    compose N M k i x = ∑ j, N k j (M j i x) :=
  map_sum (AddMonoidHom.eval x) _ _

omit [Fintype K] in
theorem run_compose (N : ∀ k j, Y j →+ Z k) (M : ∀ j i, X i →+ Y j)
    (x : ∀ i, X i) (k : K) :
    run (compose N M) x k = run N (run M x) k := by
  simp only [run, compose_apply, map_sum]
  rw [sum_comm]

omit [Fintype I] in
/-- The changing record interface is compatible with submultiplicativity;
no factor proportional to the number of intermediate records is needed. -/
theorem ColumnBound.compose {N : ∀ k j, Y j →+ Z k} {M : ∀ j i, X i →+ Y j} {b a : ℝ}
    (hN : ColumnBound N b) (hM : ColumnBound M a) (hb : 0 ≤ b) :
    ColumnBound (RecordColumnNorm.compose N M) (b * a) := by
  intro i x
  calc
    (∑ k, ‖RecordColumnNorm.compose N M k i x‖) ≤
        ∑ k, ∑ j, ‖N k j (M j i x)‖ := by
      simp only [compose_apply]
      exact sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ j, ∑ k, ‖N k j (M j i x)‖ := sum_comm
    _ ≤ ∑ j, b * ‖M j i x‖ := sum_le_sum fun j _ => hN j (M j i x)
    _ = b * ∑ j, ‖M j i x‖ := (mul_sum _ _ _).symm
    _ ≤ (b * a) * ‖x‖ :=
      (mul_le_mul_of_nonneg_left (hM i x) hb).trans_eq (mul_assoc b a _).symm

end FTQCLean.RecordColumnNorm
