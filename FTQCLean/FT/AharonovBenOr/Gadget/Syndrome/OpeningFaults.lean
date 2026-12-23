/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.DegreeReduction

/-!
# Exact influence at the opening/interpolation boundary

Aharonov–Ben-Or insert error correction before the transverse row
operation. These identities separate a row-local perturbation from a
whole erroneous column. In the ideal algebra an erroneous column can
affect every target coordinate. This is not a counterexample to the
corrected procedure.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Change one entry of the opened register before interpolation.
Every target row except that entry's own row is unchanged. -/
theorem rowAdd_entry_delta [DecidableEq J] (c : I → K) (rows : J → I → K)
    (t : J → K) (i₀ : J) (j₀ : I) (δ : K) (i : J) :
    rowAdd c (fun u j => rows u j + if u = i₀ ∧ j = j₀ then δ else 0) t i =
      rowAdd c rows t i + if i = i₀ then c j₀ * δ else 0 := by
  unfold rowAdd
  simp_rw [mul_add, Finset.sum_add_distrib, add_assoc]
  congr 1
  by_cases hi : i = i₀
  · simp [hi, mul_ite, sum_ite_eq']
  · simp [hi]

/-- In contrast, an error shared by all entries in one opened column
adds the same nonzero offset to every output row (when its weighted
amplitude is nonzero). -/
theorem rowAdd_column_delta (c : I → K) (rows : J → I → K)
    (t : J → K) (j₀ : I) (δ : K) (i : J) :
    rowAdd c (fun u j => rows u j + if j = j₀ then δ else 0) t i =
      rowAdd c rows t i + c j₀ * δ := by
  simp [rowAdd, mul_add, Finset.sum_add_distrib, add_assoc, mul_ite, sum_ite_eq']

/-- Translating the unprotected source coordinate before opening induces
the column perturbation, even though closing still cleans the ancilla. -/
theorem degreeReductionPerm_source_delta (c : I → K) (s : I → K)
    (a : J → I → K) (t : J → K) (j₀ : I) (δ : K) :
    degreeReductionPerm c ((fun j => s j + if j = j₀ then δ else 0), a, t) =
      ((fun j => s j + if j = j₀ then δ else 0), a,
        fun i => rowAdd c (openColumns s a) t i + c j₀ * δ) := by
  simp only [degreeReductionPerm, Equiv.coe_fn_mk, close_open, Prod.mk.injEq, true_and]
  funext i
  have he : openColumns (fun j => s j + if j = j₀ then δ else 0) a =
      fun u j => openColumns s a u j + if j = j₀ then δ else 0 := by
    funext u j
    rw [openColumns, openColumns, add_assoc]
  rw [he, rowAdd_column_delta]

theorem rowAdd_column_no_coordinate_survives (c : I → K) (rows : J → I → K)
    (t : J → K) (j₀ : I) (δ : K) (h : c j₀ * δ ≠ 0) :
    ∀ i, rowAdd c (fun u j => rows u j + if j = j₀ then δ else 0) t i ≠
      rowAdd c rows t i := by
  intro i hi
  rw [rowAdd_column_delta] at hi
  exact h (add_left_cancel (hi.trans (add_zero _).symm))

end FTQCLean.AharonovBenOr
