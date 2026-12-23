/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Attach

/-!
# Keeping a subsystem after a charged trace

A damaged pair still has bounded damage on the retained word.
A marked discard can disturb its local output and is charged to the
corresponding column.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {s : Finset I} {U : Matrix (I → X) J ℂ}

theorem keep_rows {V : Matrix (I → Y) Unit ℂ} {A : Matrix (I → X × Y) J ℂ}
    (ha : A ∈ Window s (besideFresh U V)) (v : I → Y) :
    rows A v ∈ Window s U := by
  let W := Window s U
  refine Submodule.span_induction (p := fun M _ => rows M v ∈ W) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨E, he, rfl⟩
    rw [resolve_left]
    refine Submodule.sum_mem _ fun w _ => ?_
    rcases restrict_record he v w with hz | ⟨_, h⟩
    · rw [hz, Matrix.zero_mul]
      exact W.zero_mem
    have hr : rows (besideFresh U V) w = V w () • U := by
      ext u j
      exact mul_comm _ _
    rw [hr, Matrix.mul_smul]
    exact W.smul_mem _ (Submodule.subset_span ⟨_, h, rfl⟩)
  · exact W.zero_mem
  · exact fun _ _ _ _ hh hg => W.add_mem hh hg
  · exact fun c _ _ hh => W.smul_mem c hh

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M] [Nonempty I]

def eraseBank (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program.Batch (fun _ : I => release L M) 1 :=
  Program.Batch.assemble _ fun _ => release_time L M

def eraseRight (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program G₁ ((L.pair M).many I) (L.many I) := (eraseBank L M I).program

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem erase_cols {n : ℕ} {A : Matrix (I → X) (I → X × Y) ℂ}
    (ha : (eraseRight L M I).act n A) :
    ∃ t : Finset I, t.card ≤ n ∧ ∀ v, cols A v = 0 ∨
      ∃ E : I → Matrix X X ℂ, (∀ i ∉ t, E i = 1) ∧ cols A v = Matrix.piKron E := by
  let := M.unpack.symm.decidableEq
  obtain ⟨k, D, rfl, hd, rfl⟩ := (eraseBank L M I).factors ha
  let t := Finset.univ.filter fun i => k i ≠ 0
  refine ⟨t, Program.count_failed k, fun v => ?_⟩
  let E := fun i => (D i).submatrix id (fun x => (x, v i))
  by_cases he : ∀ i ∉ t, E i = 1
  · exact .inr ⟨_, he, rfl⟩
  push Not at he
  obtain ⟨i, hi, h⟩ := he
  have hk : k i = 0 := by simpa [t] using hi
  obtain ⟨y, hy⟩ := release_matrix L M (hk ▸ hd i)
  have hv : y ≠ v i := by
    rintro rfl
    apply h
    ext x z
    simp [E, hy, selectRow, Matrix.one_apply]
  left
  refine piKron_dead (F := E) (i := i) ?_
  ext x z
  simp [E, hy, selectRow, hv]

omit [DecidableEq Y] in
theorem erase_spread {n : ℕ} {A : Matrix (I → X) (I → X × Y) ℂ}
    (ha : (eraseRight L M I).act n A) {B : Matrix (I → X × Y) J ℂ}
    (h : ∀ v, rows B v ∈ Window s U) :
    ∃ t : Finset I, t.card ≤ n ∧ A * B ∈ Window (t ∪ s) U := by
  obtain ⟨t, ht, he⟩ := erase_cols L M ha
  refine ⟨t, ht, ?_⟩
  rw [resolve]
  refine Submodule.sum_mem _ fun v _ => ?_
  rcases he v with hv | ⟨E, hE, hv⟩
  · simp [hv]
  rw [hv]
  exact window_site hE (h v)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
