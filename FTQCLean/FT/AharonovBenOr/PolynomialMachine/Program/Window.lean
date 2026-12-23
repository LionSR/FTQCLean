/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Reversible

/-!
# Faults in a specified set of columns

Each generator has arbitrary linear maps in the affected columns.
All logical inputs share one linear combination. The site set is
kept through composition to account for overlap.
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

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {s t : Finset I} {U A B : Matrix (I → X) J ℂ}

def Window (s : Finset I) (U : Matrix (I → X) J ℂ) :
    Submodule ℂ (Matrix (I → X) J ℂ) :=
  Submodule.span ℂ {V | ∃ E : I → Matrix X X ℂ, (∀ i ∉ s, E i = 1) ∧
    V = Matrix.piKron E * U}

theorem window_unit (U : Matrix (I → X) J ℂ) (s : Finset I) : U ∈ Window s U := by
  refine Submodule.subset_span ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
  rw [Matrix.piKron_one, Matrix.one_mul]

theorem window_mono (h : s ⊆ t) (U : Matrix (I → X) J ℂ) :
    Window s U ≤ Window t U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, he, rfl⟩
  exact Submodule.subset_span ⟨E, fun i hi => he i (fun hx => hi (h hx)), rfl⟩

theorem empty_window (h : A ∈ Window ∅ U) : ∃ c : ℂ, A = c • U := by
  suffices Window ∅ U ≤ Submodule.span ℂ {U} from
    (Submodule.mem_span_singleton.mp (this h)).imp fun _ hc => hc.symm
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, he, rfl⟩
  rw [show E = fun _ => 1 from funext fun i => he i (notMem_empty i),
    Matrix.piKron_one, Matrix.one_mul]
  exact Submodule.subset_span (Set.mem_singleton U)

theorem window_site {E : I → Matrix X X ℂ} (he : ∀ i ∉ s, E i = 1)
    (h : A ∈ Window t U) : Matrix.piKron E * A ∈ Window (s ∪ t) U := by
  let W := Window (s ∪ t) U
  refine Submodule.span_induction (p := fun M _ => Matrix.piKron E * M ∈ W)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨D, hd, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.piKron_mul]
    refine Submodule.subset_span ⟨_, fun i hi => ?_, rfl⟩
    rw [he i (fun hi' => hi (mem_union_left _ hi')),
      hd i (fun hi' => hi (mem_union_right _ hi')), Matrix.one_mul]
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hm

theorem window_join (h : A ∈ Window t U) : Window s A ≤ Window (s ∪ t) U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, he, rfl⟩
  exact window_site he h

theorem window_after [Fintype J] (h : A ∈ Window s U) (R : Matrix J Z ℂ) :
    A * R ∈ Window s (U * R) := by
  let W := Window s (U * R)
  refine Submodule.span_induction (p := fun M _ => M * R ∈ W) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨E, he, rfl⟩
    exact Submodule.subset_span ⟨E, he, Matrix.mul_assoc _ _ _⟩
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.add_mul]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem _ hm

end

end FTQCLean.AharonovBenOr.PolynomialMachine
