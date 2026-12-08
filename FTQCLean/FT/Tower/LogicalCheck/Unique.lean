/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LogicalCheck.Engine

/-!
# Uniqueness of a stabilizer state

A complete set of independent commuting signed Pauli operators of `X` type and of `Z` type fixes
at most one state up to a scalar (Gottesman, Section 3.2 and Section 6.2: a stabilizer group with
`n` independent generators on `n` qubits fixes a one-dimensional space). This file proves the
statement in the form used for the comparison of two matrices satisfying the same operators: for
functions `v, w` on an additive group `V` (the configurations of the qubits) fixed by

* `Z` constraints `v u ≠ 0 → z_i u = s_i` for additive functionals `z_i`, and
* `X` constraints `v (u + x_j) = (-1)^{σ_j} v u`,

where readers `c_j` with `c_j x_k = δ_{jk}` select a pivot of each `X` operator, every `z_i`
vanishes on every `x_j`, and a configuration is determined by the values of the `z_i` and `c_j`
(the echelon form of the stabilizer generators), the values of `v` and `w` are proportional:
`v u * w c = w u * v c` for the base configuration `c` with `z_i c = s_i` and `c_j c = 0`.

## Main statements

* `FTQCLean.Tower.LogicalCheck.stab_unique`: the proportionality of two fixed functions.
-/

open Finset

namespace FTQCLean.Tower.LogicalCheck

variable {V : Type} [AddCommGroup V] {r s : ℕ}

/-- Data of a complete set of `Z` and `X` constraints in echelon form. -/
structure StabData (V : Type) [AddCommGroup V] (r s : ℕ) where
  /-- The `Z` functionals. -/
  z : Fin r → V →+ F2
  /-- The signs of the `Z` constraints. -/
  zs : Fin r → F2
  /-- The `X` translations. -/
  x : Fin s → V
  /-- The signs of the `X` constraints. -/
  xs : Fin s → F2
  /-- The pivot readers of the `X` translations. -/
  c : Fin s → V →+ F2

namespace StabData

variable (D : StabData V r s)

/-- A function on `V` is fixed by the constraints of `D`. -/
def Fixes (v : V → ℂ) : Prop :=
  (∀ i u, v u ≠ 0 → D.z i u = D.zs i) ∧ ∀ j u, v (u + D.x j) = sgnC (D.xs j) * v u

/-- The constraints are in echelon form and complete. -/
structure IsEchelon : Prop where
  /-- The readers select the pivots of the translations. -/
  c_x : ∀ j k, D.c j (D.x k) = if j = k then 1 else 0
  /-- The `Z` functionals commute with the translations. -/
  z_x : ∀ i j, D.z i (D.x j) = 0
  /-- A configuration is determined by the values of the functionals and readers. -/
  sep : ∀ u u', (∀ i, D.z i u = D.z i u') → (∀ j, D.c j u = D.c j u') → u = u'

theorem fixes_sum {v : V → ℂ} (hv : D.Fixes v) (S : Finset (Fin s)) (u : V) :
    v (u + ∑ j ∈ S, D.x j) = (∏ j ∈ S, sgnC (D.xs j)) * v u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha, add_left_comm, add_comm (D.x a), hv.2, ih, mul_assoc]

/-- **Two functions fixed by a complete set of constraints are proportional.** -/
theorem stab_unique (hD : D.IsEchelon) {v w : V → ℂ} (hv : D.Fixes v) (hw : D.Fixes w)
    (c : V) (hcz : ∀ i, D.z i c = D.zs i) (hcc : ∀ j, D.c j c = 0) (u : V) :
    v u * w c = w u * v c := by
  classical
  by_cases hu : ∀ i, D.z i u = D.zs i
  · set S := Finset.univ.filter fun j => D.c j u = 1 with hS
    have hu' : u + ∑ j ∈ S, D.x j = c := by
      refine hD.sep _ _ (fun i => ?_) (fun j => ?_)
      · rw [map_add, map_sum, Finset.sum_eq_zero (fun j _ => hD.z_x i j), add_zero, hu, hcz]
      · rw [map_add, map_sum, hcc]
        simp_rw [hD.c_x]
        rw [Finset.sum_ite_eq]
        by_cases hj : D.c j u = 1
        · rw [ite_eq_left_iff.2 (fun h => absurd (by simpa [hS] using hj) h), hj]; decide
        · rw [ite_eq_right_iff.2 (fun h => absurd h (by simpa [hS] using hj))]
          rcases F2.eq_zero_or_eq_one (D.c j u) with h | h
          · rw [h]; rfl
          · exact absurd h hj
    have ev := D.fixes_sum hv S u
    have ew := D.fixes_sum hw S u
    rw [hu'] at ev ew
    rw [ev, ew]
    ring
  · push Not at hu
    obtain ⟨i, hi⟩ := hu
    have h1 : v u = 0 := by by_contra h; exact hi (hv.1 i u h)
    have h2 : w u = 0 := by by_contra h; exact hi (hw.1 i u h)
    rw [h1, h2]; ring

end StabData

end FTQCLean.Tower.LogicalCheck
