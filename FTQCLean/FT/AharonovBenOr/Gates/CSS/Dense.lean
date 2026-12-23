/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Overlap
import Mathlib.Tactic.DeriveFintype

/-!
# An inverse-closed three-qubit presentation of the CSS gates

All gates used below are drawn from section 5.2, with physical
waiting, permutation of wires and at most three elementary ticks.
The three-qubit density statement implies Theorem 11 on five
qubits by arbitrary placement.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

inductive Seed where
  | rotate
  | flip
  | toffoli
  | hadamards
  | phase
  deriving Fintype, DecidableEq

def matrix : Seed → U₃
  | .rotate => permutation cycle
  | .flip => permutation last
  | .toffoli => permutation toffoli
  | .hadamards => walsh
  | .phase => phase3

def letters : Set U₃ :=
  Set.range matrix ∪ Set.range (fun x => (matrix x)⁻¹)

theorem finite : letters.Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem inverse : ∀ g ∈ letters, g⁻¹ ∈ letters := by
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact .inr ⟨x, rfl⟩
  exact .inl ⟨x, (inv_inv _).symm⟩

theorem universal : Universal letters := by
  refine ⟨inverse, ?_⟩
  let K := Subgroup.closure (letters ∪ ScalarSet Cube)
  have hg : AllPhases K := fun _ h => Subgroup.subset_closure (.inr h)
  have hs (x : Seed) : matrix x ∈ K := Subgroup.subset_closure (.inl (.inl ⟨_, rfl⟩))
  have hp : AllPerm K := permutations (hs .rotate) (hs .flip) (hs .toffoli)
  have hr := relative_phases hp (D := phase3) (hs .phase) phase3_diagonal
    (a := top) (b := below) (by decide) rfl rfl
  exact hr.dense (by decide) hp hg (F := walsh) (hs .hadamards) walsh_mixes
    (a := origin) (b := unit) (by decide) walsh_trace (by decide)

end

end FTQCLean.AharonovBenOr.CSSGates
