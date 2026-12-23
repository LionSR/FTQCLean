/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Decision

/-!
# Record-by-record control with errors on both sides

The proof contracts the full coherent matrix in two sums. Different
private views are allowed, and overlapping bad columns are only
charged once in the conclusion.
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

theorem reliable_empty (f : Decision I X Y) (r : I → Y) : Reliable ∅ f r := by
  intro i _ w hw
  rw [show w = r from funext fun j => (hw j (notMem_empty _)).symm]

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {s t : Finset I} {f : Decision I X Y}
  {V : Matrix (I → X) (I → X × Y) ℂ} {U T : Matrix (I → X × Y) J ℂ}

theorem LocalDecisions.send (h : LocalDecisions s f V) (hT : T ∈ Window t U)
    (K : Submodule ℂ (Matrix (I → X) J ℂ))
    (hh : ∀ r, rows U r = 0 ∨
      (Reliable (s ∪ t) f r ∧ Window (s ∪ t) (decided f r * rows U r) ≤ K)) :
    V * T ∈ K := by
  refine Submodule.span_induction (p := fun M _ => V * M ∈ K) ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨D, hd, rfl⟩
    rw [resolve]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [resolve_left, Matrix.mul_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rcases restrict_record hd v r with he | ⟨ha, he⟩
    · rw [he, Matrix.zero_mul, Matrix.mul_zero]
      exact K.zero_mem
    rcases hh r with hz | ⟨hr, hk⟩
    · simp [hz]
    exact hk (response_reliable (h v) hr ha he _)
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact K.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact K.smul_mem _ hm

theorem LocalDecisions.transfer (h : LocalDecisions s f V) (hT : T ∈ Window t U)
    (A : Matrix (I → X) J ℂ)
    (hh : ∀ r, rows U r = 0 ∨
      (Reliable (s ∪ t) f r ∧ decided f r * rows U r ∈ Window (s ∪ t) A)) :
    V * T ∈ Window (s ∪ t) A := by
  apply h.send hT
  intro r
  rcases hh r with hz | ⟨hr, hm⟩
  · exact .inl hz
  refine .inr ⟨hr, ?_⟩
  simpa only [Finset.union_self] using window_join (s := s ∪ t) hm

end

end FTQCLean.AharonovBenOr.PolynomialMachine
