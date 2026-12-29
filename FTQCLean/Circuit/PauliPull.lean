/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.LocalPull

/-!
# Heisenberg propagation through a Clifford circuit with Pauli measurements

When records are ignored, an anticommuting measurement kills a Pauli
observable. Every other step maps it to a Pauli observable.
-/

open Matrix Finset Pauli FTQCLean.Semantics

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pull_gate (g : CliffordGate ι) (E : Pauli ι) :
    pull [.gate g] (toMatrix E) = toMatrix (g.toPauliAut⁻¹ E) := by
  have he := g.toMatrix_mul_toMatrix (g.toPauliAut⁻¹ E)
  rw [← g.toPauliAut_apply, PauliAut.apply_inv_apply] at he
  have hu : g.toMatrixᴴ * g.toMatrix = 1 := (mem_unitaryGroup_iff').mp g.toMatrix_mem_unitaryGroup
  rw [pull_apply]
  change (∑ _ : Fin 0 → F2, (1 * g.toMatrix)ᴴ * toMatrix E * (1 * g.toMatrix)) = _
  rw [Fintype.sum_unique, Matrix.one_mul, Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, hu,
    Matrix.one_mul]

/-- A single recorded outcome preserves just the commuting part. -/
theorem project_pauli {P : Pauli ι} (hp : P.IsHermitian) (E : Pauli ι) (b : F2) :
    (measProj P b)ᴴ * toMatrix E * measProj P b =
      if Symp.form E.toSymp P.toSymp = 0 then toMatrix E * measProj P b else 0 := by
  rw [(measProj_isHermitian hp _).eq, measProj_mul_toMatrix, Matrix.mul_assoc]
  rcases F2.eq_zero_or_eq_one (Symp.form E.toSymp P.toSymp) with h0 | h1
  · rw [ite_eq_left h0, h0, add_zero, measProj_mul_self hp]
  have ho : measProj P (b + 1) * measProj P b = 0 := by
    rw [measProj, signed_add_one, toMatrix_neg, Matrix.smul_mul,
      Matrix.add_mul, Matrix.one_mul, Matrix.neg_mul, toMatrix_signed_mul_measProj hp,
      add_neg_cancel, smul_zero]
  rw [ite_eq_right (ne_zero_of_eq_one h1), h1, ho, Matrix.mul_zero]

theorem pull_measurement {P : Pauli ι} (hp : P.IsHermitian) (E : Pauli ι) :
    pull [.mpp P] (toMatrix E) =
      if Symp.form E.toSymp P.toSymp = 0 then toMatrix E else 0 := by
  rw [pull_apply]
  simp only [branchOp, Matrix.one_mul, project_pauli hp]
  split_ifs with hh
  · have hu := pull_one (show MeasHermitian [.mpp P] from ⟨hp, trivial⟩)
    rw [pull_apply] at hu
    simp only [branchOp, Matrix.one_mul, Matrix.mul_one, (measProj_isHermitian hp _).eq,
      measProj_mul_self hp] at hu
    rw [← Matrix.mul_sum, hu, Matrix.mul_one]
  exact sum_const_zero

/-- The same Clifford suffix acts on every surviving Pauli. A measurement
can remove a term, but does not change this candidate action. -/
def pullAut : FlatCircuit ι → PauliAut ι
  | [] => 1
  | .gate g :: m => g.toPauliAut⁻¹ * pullAut m
  | .mpp _ :: m => pullAut m

/-- Pulling an observable through an unconditional circuit either kills
it or implements the common inverse Clifford action. -/
theorem pull_pauli {m : FlatCircuit ι} (h : m.MeasHermitian) (E : Pauli ι) :
    m.pull (toMatrix E) = 0 ∨ m.pull (toMatrix E) = toMatrix (m.pullAut E) := by
  induction m with
  | nil => exact Or.inr (pull_nil _)
  | cons g m ih =>
    obtain ⟨hg, hm⟩ := (measHermitian_append_iff [g] m).mp h
    rw [show g :: m = [g] ++ m from rfl, pull_append]
    rcases ih hm with h0 | hp
    · exact Or.inl (by rw [h0, map_zero])
    rw [hp]
    cases g with
    | gate g => exact Or.inr (pull_gate g _)
    | mpp G =>
      rw [pull_measurement hg.1]
      split_ifs
      · exact Or.inr rfl
      exact Or.inl rfl

end FlatCircuit
