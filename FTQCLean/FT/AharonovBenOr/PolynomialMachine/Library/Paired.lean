/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Split
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Attach

/-!
# Pairs of encoded blocks with distinct logical inputs

The pairing interleaves the physical letters but leaves two logical
indices. The support bound is a union, including when the incoming
joint error acts on both sides in the same column.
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

variable {K : Type}

def paired (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ) :
    Matrix (I → X × Y) (J × K) ℂ :=
  zipped (U.submatrix id Prod.fst) (V.submatrix id Prod.snd)

def together (C : Matrix (I → X) (I → X) ℂ) (D : Matrix (I → Y) (I → Y) ℂ) :
    Matrix (I → X × Y) (I → X × Y) ℂ :=
  Matrix.of fun x y => C (fun i => (x i).1) (fun i => (y i).1) *
    D (fun i => (x i).2) (fun i => (y i).2)

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem paired_mul (C : Matrix (I → X) (I → X) ℂ) (D : Matrix (I → Y) (I → Y) ℂ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ) :
    together C D * paired U V = paired (C * U) (D * V) := by
  ext x j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (combineEquiv I X Y), Fintype.sum_prod_type]
  change _ = (C * U) (fun i => (x i).1) j.1 * (D * V) (fun i => (x i).2) j.2
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact mul_mul_mul_comm _ _ _ _ |>.trans (mul_comm _ _)

theorem paired_error (E : I → Matrix X X ℂ) (F : I → Matrix Y Y ℂ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ) :
    Matrix.piKron (fun i => E i ⊗ₖ F i) * paired U V =
      paired (Matrix.piKron E * U) (Matrix.piKron F * V) :=
  (zip_apply E F (U.submatrix id Prod.fst) (V.submatrix id Prod.snd)).symm

variable [DecidableEq X] [DecidableEq Y]
  {s t : Finset I} {U A : Matrix (I → X) J ℂ} {V B : Matrix (I → Y) K ℂ}

theorem paired_window (ha : A ∈ Window s U) (hb : B ∈ Window t V) :
    paired A B ∈ Window (s ∪ t) (paired U V) :=
  zip_window (pull_window ha Prod.fst) (pull_window hb Prod.snd)

theorem paired_induction {T : Matrix (I → X × Y) (J × K) ℂ}
    (h : T ∈ Window s (paired U V))
    (W : Submodule ℂ (Matrix (I → X × Y) (J × K) ℂ))
    (hp : ∀ A ∈ Window s U, ∀ B ∈ Window s V, paired A B ∈ W) : T ∈ W := by
  refine (show Window s (paired U V) ≤ W from ?_) h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hd, rfl⟩
  obtain ⟨c, E, F, he, hm⟩ := split_columns D s hd
  rw [hm, Matrix.sum_mul]
  refine W.sum_mem fun z _ => ?_
  rw [Matrix.smul_mul, paired_error]
  exact W.smul_mem _ (hp _ (Submodule.subset_span ⟨E z, fun i hi => (he z i hi).1, rfl⟩)
    _ (Submodule.subset_span ⟨F z, fun i hi => (he z i hi).2, rfl⟩))

end

end FTQCLean.AharonovBenOr.PolynomialMachine
