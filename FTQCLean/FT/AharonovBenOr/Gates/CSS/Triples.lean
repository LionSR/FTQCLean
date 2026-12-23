/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Phase

/-!
# A three-tick implementation of every presentation letter

All operations are accounted for, including the idle slots used
to synchronize branches. Each execution occupies three wires and
has at most nine physical locations.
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

open LevelReduction

abbrev Layer := Program alphabet triple triple

def pad (P : Layer) := (P.seq idle3).seq idle3

theorem pad_exact {P : Layer} {u : U₃} (h : P.Exact u.val) : (pad P).Exact u.val := by
  have he := (h.seq idle3_exact).seq idle3_exact
  rwa [Matrix.one_mul, Matrix.one_mul] at he

def execution : Seed → Bool → Layer
  | .rotate, false => (leftSwap.seq rightSwap).seq idle3
  | .rotate, true => (rightSwap.seq leftSwap).seq idle3
  | .flip, _ => pad invertBit
  | .toffoli, _ => pad product
  | .hadamards, _ => pad allHadamards
  | .phase, false => pad applyPhase
  | .phase, true => (applyPhase.seq applyPhase).seq applyPhase

theorem cost (g : Seed) (b : Bool) :
    (execution g b).time = 3 ∧ (execution g b).size ≤ 9 ∧ (execution g b).space = 3 := by
  cases g <;> cases b <;> decide

theorem execute : ∀ g, (execution g false).Exact (matrix g).val
  | .rotate => by
    have h := cycle_exact.seq idle3_exact
    rwa [Matrix.one_mul] at h
  | .flip => pad_exact invertBit_exact
  | .toffoli => pad_exact product_exact
  | .hadamards => pad_exact allHadamards_exact
  | .phase => pad_exact applyPhase_exact

theorem execute_inverse : ∀ g, (execution g true).Exact ((matrix g)⁻¹ : U₃).val
  | .rotate => by
    have h := uncycle_exact.seq idle3_exact
    rwa [Matrix.one_mul] at h
  | .flip => by rw [matrix, last_inverse]; exact pad_exact invertBit_exact
  | .toffoli => by rw [matrix, toffoli_inverse]; exact pad_exact product_exact
  | .hadamards => by rw [matrix, walsh_star]; exact pad_exact allHadamards_exact
  | .phase => inversePhase_exact

theorem assembled (u : U₃) (hu : u ∈ letters) :
    ∃ P : Layer, P.Exact u.val ∧ P.time = 3 ∧ P.size ≤ 9 ∧ P.space = 3 := by
  rcases hu with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨_, execute x, cost x false⟩
  exact ⟨_, execute_inverse x, cost x true⟩

end

end FTQCLean.AharonovBenOr.CSSGates
