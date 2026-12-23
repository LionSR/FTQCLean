/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Feed

/-!
# Combining live blocks and fresh targets

Two logical column indices may share an arbitrary reference. Even
the disturbed term factors only across sites in the generators.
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

def zipped (A : Matrix (I → X) J ℂ) (B : Matrix (I → Y) J ℂ) :
    Matrix (I → X × Y) J ℂ := Matrix.of fun u j =>
      A (fun i => (u i).1) j * B (fun i => (u i).2) j

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem zip_apply (E : I → Matrix X X ℂ) (F : I → Matrix Y Y ℂ)
    (A : Matrix (I → X) J ℂ) (B : Matrix (I → Y) J ℂ) :
    zipped (Matrix.piKron E * A) (Matrix.piKron F * B) =
      Matrix.piKron (fun i => E i ⊗ₖ F i) * zipped A B := by
  ext u j
  rw [zipped, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (combineEquiv I X Y), Fintype.sum_prod_type]
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.piKron_apply, Matrix.kroneckerMap_apply, Finset.prod_mul_distrib]
  change ((∏ i, F i (u i).2 (y i)) * B y j) * ((∏ i, E i (u i).1 (x i)) * A x j) =
    ((∏ i, E i (u i).1 (x i)) * ∏ i, F i (u i).2 (y i)) * (A x j * B y j)
  ring

variable [DecidableEq X] [DecidableEq Y] {s t : Finset I}
  {A U : Matrix (I → X) J ℂ} {B V : Matrix (I → Y) J ℂ}

theorem zip_window (ha : A ∈ Window s U) (hb : B ∈ Window t V) :
    zipped A B ∈ Window (s ∪ t) (zipped U V) := by
  let W := Window (s ∪ t) (zipped U V)
  refine Submodule.span_induction₂ (p := fun A B _ _ => zipped A B ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨E, he, rfl⟩ ⟨F, hf, rfl⟩
    rw [zip_apply]
    refine Submodule.subset_span ⟨_, fun i hi => ?_, rfl⟩
    rw [he i (fun h => hi (mem_union_left _ h)), hf i (fun h => hi (mem_union_right _ h)),
      Matrix.one_kronecker_one]
  · intro A _
    convert W.zero_mem using 1
    ext
    simp [zipped]
  · intro B _
    convert W.zero_mem using 1
    ext
    simp [zipped]
  · intro A B C _ _ _ ha hb
    convert W.add_mem ha hb using 1
    ext
    simp [zipped, add_mul]
  · intro A B C _ _ _ hb hc
    convert W.add_mem hb hc using 1
    ext
    simp [zipped, mul_add]
  · intro c A B _ _ h
    convert W.smul_mem c h using 1
    ext
    simp [zipped]
    ring
  · intro c A B _ _ h
    convert W.smul_mem c h using 1
    ext
    simp [zipped]
    ring

omit [Fintype Y] [DecidableEq Y] in
theorem pull_window (ha : A ∈ Window s U) (u : Z → J) :
    A.submatrix id u ∈ Window s (U.submatrix id u) := by
  let W := Window s (U.submatrix id u)
  refine Submodule.span_induction (p := fun M _ => M.submatrix id u ∈ W) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨E, he, rfl⟩
    exact Submodule.subset_span ⟨E, he, rfl⟩
  · simp
  · intro B C _ _ hb hc
    exact W.add_mem hb hc
  · intro c B _ hb
    exact W.smul_mem _ hb

end

end FTQCLean.AharonovBenOr.PolynomialMachine
