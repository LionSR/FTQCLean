/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Interface

/-!
# Parallel substitution with separate live wire sets

The tensor law is conditional on one fixed physical history.
The choice of replacements in one region may depend on the same
global fault draw as those in the other.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

def parallel (U : Space Q B A) (V : Space Q D C) : Space Q (side B D) (side A C) :=
  Submodule.span ℂ {T | ∃ M ∈ U, ∃ N ∈ V, T = beside M N}

variable {b : Boundary Q X} {U : Space Q B A} {V : Space Q D C}
    {S : Space X B A} {T : Space X D C}

theorem parallel_mem {M : Act Q B A} {N : Act Q D C} (hm : M ∈ U) (hn : N ∈ V) :
    beside M N ∈ parallel U V :=
  Submodule.subset_span ⟨M, hm, N, hn, rfl⟩

theorem right_parallel {α : A → Bool} {γ : C → Bool}
    (h : RightClosed U α) (k : RightClosed V γ) :
    RightClosed (parallel U V) (Sum.elim α γ) := by
  intro M hm L hl
  refine Submodule.span_induction (p := fun N _ => N * bank L ∈ parallel U V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [bank_side, beside_mul]
    exact parallel_mem (h hm fun i => hl (.inl i)) (k hn fun i => hl (.inr i))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact (parallel U V).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact (parallel U V).smul_mem c hm

theorem left_parallel {β : B → Bool} {δ : D → Bool}
    (h : LeftClosed U β) (k : LeftClosed V δ) :
    LeftClosed (parallel U V) (Sum.elim β δ) := by
  intro M hm L hl
  refine Submodule.span_induction (p := fun N _ => bank L * N ∈ parallel U V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [bank_side, beside_mul]
    exact parallel_mem (h hm fun i => hl (.inl i)) (k hn fun i => hl (.inr i))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact (parallel U V).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact (parallel U V).smul_mem c hm

theorem Fits.tensor_mem (u : Fits b U S) (v : Fits b V T)
    {M : Act X B A} {N : Act X D C} (hm : M ∈ S) (hn : N ∈ T) :
    beside M N ∈ b.through (Sum.elim u.input v.input) (Sum.elim u.output v.output)
      (parallel U V) := by
  let W := b.through (Sum.elim u.input v.input) (Sum.elim u.output v.output) (parallel U V)
  refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (u.inside hm) (v.inside hn)
  · rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
    rw [← beside_mul, ← beside_mul, beside_bank, beside_bank]
    exact b.factor (hd.side hl) (he.side hr) (parallel_mem hg hh)
  · intro x _
    simp [beside]
  · intro x _
    simp [beside]
  · intro a d e _ _ _ ha hd
    rw [beside, Matrix.add_kronecker, Matrix.submatrix_add]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [beside, Matrix.kronecker_add, Matrix.submatrix_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [beside, Matrix.kronecker_smul, Matrix.submatrix_smul]
    exact W.smul_mem c h

def Fits.tensor (u : Fits b U S) (v : Fits b V T) :
    Fits b (parallel U V) (parallel S T) where
  input := Sum.elim u.input v.input
  output := Sum.elim u.output v.output
  before := right_parallel u.before v.before
  after := left_parallel u.after v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact u.tensor_mem v hm hn

end

end FTQCLean.AharonovBenOr.LevelReduction
