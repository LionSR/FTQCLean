/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Window

/-!
# Transport through a parallel group of isometries

Arbitrary marked subcircuits are pushed past the clean product
by a left inverse, preserving unmarked columns.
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
  [Fintype Y] [DecidableEq Y]
  {s t : Finset I} {U T : Matrix (I → X) J ℂ}
  {F D : I → Matrix Y X ℂ}

theorem window_factor (hf : ∀ i, (F i)ᴴ * F i = 1) (hd : ∀ i ∉ s, D i = F i)
    (U : Matrix (I → X) J ℂ) :
    Matrix.piKron D * U ∈ Window s (Matrix.piKron F * U) := by
  let E (i : I) := if i ∈ s then D i * (F i)ᴴ else 1
  refine Submodule.subset_span ⟨E, fun i hi => ite_eq_right hi, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.piKron_mul]
  congr 2
  funext i
  by_cases hi : i ∈ s
  · rw [show E i = _ from ite_eq_left hi, Matrix.mul_assoc, hf, Matrix.mul_one]
  rw [show E i = _ from ite_eq_right hi, Matrix.one_mul, hd i hi]

theorem window_run (hf : ∀ i, (F i)ᴴ * F i = 1) (hd : ∀ i ∉ s, D i = F i)
    (ht : T ∈ Window t U) :
    Matrix.piKron D * T ∈ Window (s ∪ t) (Matrix.piKron F * U) := by
  let W := Window (s ∪ t) (Matrix.piKron F * U)
  refine Submodule.span_induction (p := fun M _ => Matrix.piKron D * M ∈ W)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨E, he, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.piKron_mul]
    refine window_factor hf (fun i hi => ?_) _
    rw [he i (fun hi' => hi (mem_union_right _ hi')), Matrix.mul_one,
      hd i (fun hi' => hi (mem_union_left _ hi'))]
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hm

theorem window_perm (f : I → Equiv.Perm X) {R : I → Matrix X X ℂ}
    (hr : ∀ i ∉ s, R i = forwardMatrix (f i)) (U : Matrix (I → X) J ℂ) :
    Matrix.piKron R * U ∈ Window s (Matrix.piKron (fun i => forwardMatrix (f i)) * U) :=
  window_factor (fun i => forward_gram (f i)) hr U

theorem window_batch {L : Layout Σp X} {M : Layout Σp Y}
    {P : I → Program G₁ L M} {k n : ℕ} (b : Program.Batch P k)
    (hf : ∀ i, (F i)ᴴ * F i = 1) (hp : ∀ i, (P i).Line (F i))
    {R : Matrix (I → Y) (I → X) ℂ} (h : b.program.act n R) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ {t} (U T : Matrix (I → X) J ℂ),
      T ∈ Window t U → R * T ∈ Window (s ∪ t) (Matrix.piKron F * U) := by
  obtain ⟨s, D, z, hs, hd, rfl⟩ := b.spread hp h
  refine ⟨s, hs, ?_⟩
  intro t U T ht
  rw [Matrix.smul_mul]
  exact Submodule.smul_mem _ _ (window_run hf hd ht)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
