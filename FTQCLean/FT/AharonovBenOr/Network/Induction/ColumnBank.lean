/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSupport

/-!
# Combining column supports for parallel recovery

A tensor of two summands disturbed on masks s and t is supported
on their union. A clean arm costs zero columns. Moving an entire
block preserves this column bound.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {E₀ : Mat (words S Q) Q} {a b n : ℕ}

theorem columnErrors_mono (h : a ≤ b) :
    columnErrors E₀ A a ≤ columnErrors E₀ A b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, R, hs, hr, rfl⟩
  exact Submodule.subset_span ⟨s, R, hs.trans h, hr, rfl⟩

theorem combine_errors {M : InputCols Q S A} {N : InputCols Q S B}
    (hm : M ∈ columnErrors E₀ A a) (hn : N ∈ columnErrors E₀ B b) :
    beside M N ∈ columnErrors E₀ (side A B) (a + b) := by
  let W := columnErrors E₀ (side A B) (a + b)
  refine Submodule.span_induction₂ (p := fun (m : InputCols Q S A) (n : InputCols Q S B) _ _ =>
    beside m n ∈ W) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · rintro _ _ ⟨s, R, hs, hr, rfl⟩ ⟨t, L, ht, hl, rfl⟩
    refine Submodule.subset_span ⟨s ∪ t, Sum.elim R L, (card_union_le _ _).trans
      (Nat.add_le_add hs ht), ?_, ?_⟩
    · rintro (x | x) i hi
      · exact hr x i (fun he => hi (mem_union_left _ he))
      exact hl x i (fun he => hi (mem_union_right _ he))
    unfold insertErrors
    rw [bank_side (A := A) (B := B)]
    rfl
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

theorem move_errors (e : B ≃ A) {M : InputCols Q S A} (hm : M ∈ columnErrors E₀ A n) :
    rename e e M ∈ columnErrors E₀ B n := by
  let W := columnErrors E₀ B n
  refine Submodule.span_induction (p := fun (m : InputCols Q S A) _ => rename e e m ∈ W)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨s, R, hs, hr, rfl⟩
    exact Submodule.subset_span ⟨s, fun i => R (e i), hs, fun i => hr (e i), rename_bank e _⟩
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro a M _ hm
    exact W.smul_mem a hm

theorem one_errors {R : Mat (words S Q) Q} (hr : R ∈ siteImages E₀ n) :
    bank (fun _ : one => R) ∈ columnErrors E₀ one n := by
  let W := columnErrors E₀ one n
  rw [one_bank]
  refine Submodule.span_induction (p := fun M _ =>
    M.submatrix (oneBasis (words S Q)) (oneBasis Q) ∈ W) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨s, L, hs, hl, rfl⟩
    exact Submodule.subset_span ⟨s, fun _ => L, hs, fun _ => hl, (one_bank _).symm⟩
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro a M _ hm
    exact W.smul_mem a hm

end

end FTQCLean.AharonovBenOr.LevelReduction
