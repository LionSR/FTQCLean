/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.QuantumRecordInstrument

/-!
# Read a classical flag without measuring its quantum degeneracy

A physical basis label can have the same flag as many other labels.
The operator for one record is the projector onto the whole fiber.
In particular an external reference is not itself a measurement.
-/

open Finset Matrix
open scoped Matrix ComplexOrder

namespace FTQCLean.RecordedKraus

variable {A B F : Type} [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]

/-- The original diagonal projectors indexed by the actual flag. -/
abbrev flagRead (flag : B → F) : KrausFamily B B :=
  ⟨F, fun f => Matrix.diagonal fun b => if flag b = f then 1 else 0⟩

theorem flagRead_isTP (flag : B → F) : (flagRead flag).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  ext b b'
  by_cases h : b = b'
  · subst b'
    simp only [Matrix.sum_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    simp [apply_ite]
  · simp [Matrix.sum_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Entries with two different quantum basis coordinates in the same
flag fiber survive a given readout coherently. -/
theorem flagRead_entry (flag : B → F) (ρ : Matrix B B ℂ) (f : F) (b b' : B) :
    branch (flagRead flag) ρ f b b' =
      if flag b = f ∧ flag b' = f then ρ b b' else 0 := by
  simp only [branch, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : flag b = f <;> by_cases h' : flag b' = f <;> simp [h, h']

section Composite

variable [Fintype A] [DecidableEq A]

/-- First run the physical operation, then read the flag at its actual
output, rather than relabeling an already measured flag. -/
abbrev readAfter (K : KrausFamily A B) (flag : B → F) : KrausFamily A B :=
  bind K (fun _ => flagRead flag)

omit [Fintype A] [DecidableEq A] in
theorem readAfter_effect (K : KrausFamily A B) (flag : B → F) :
    (readAfter K flag).effect = K.effect :=
  bind_effect _ _ (fun _ => flagRead_isTP flag)

omit [Fintype A] in
theorem readAfter_isTP (K : KrausFamily A B) (flag : B → F) (hK : K.IsTP) :
    (readAfter K flag).IsTP :=
  bind_isTP _ _ hK (fun _ => flagRead_isTP flag)

/-- The true observed flag carried by a terminal alternative. -/
def readReport (K : KrausFamily A B) (flag : B → F) (i : (readAfter K flag).Index) : F :=
  i.2

omit [DecidableEq A] in
/-- A single reported value projects each physical alternative first
and sums their matrices only afterwards. -/
theorem readAfter_outcome_entry (K : KrausFamily A B) (flag : B → F)
    (ρ : Matrix A A ℂ) (f : F) (b b' : B) :
    outcome (F := F) (readAfter K flag) (readReport K flag) ρ f b b' =
      if flag b = f ∧ flag b' = f then K.map ρ b b' else 0 := by
  rw [outcome_entry]
  simp only [sum_filter]
  change (∑ kf : Σ _ : K.Index, F,
    if kf.2 = f then branch (readAfter K flag) ρ kf b b' else 0) = _
  rw [Fintype.sum_sigma]
  simp only [sum_ite_eq', mem_univ, ite_true]
  have branchEq (k : K.Index) : branch (readAfter K flag) ρ ⟨k, f⟩ =
      branch (flagRead flag) (branch K ρ k) f := bind_branch _ _ _ _ _
  simp_rw [branchEq, flagRead_entry]
  by_cases h : flag b = f ∧ flag b' = f
  · simp only [h, and_self, ite_true, KrausFamily.map_apply, Matrix.sum_apply, branch]
  · simp [h]

end Composite
end FTQCLean.RecordedKraus
