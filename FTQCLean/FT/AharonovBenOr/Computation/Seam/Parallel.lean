/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Fit

/-!
# Disjoint unions of live radius maps
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {a : A → ℕ} {b : B → ℕ} {d : C → ℕ} {f : F → ℕ}

theorem Input.side {α : A → Bool} {γ : C → Bool}
    {L : A → Mat Q (words S Q)} {T : C → Mat Q (words S Q)}
    (h : Input c a α L) (g : Input c d γ T) :
    Input (A := side A C) c (Sum.elim a d) (Sum.elim α γ) (Sum.elim L T) := by
  rintro (i | j)
  · exact h i
  exact g j

theorem Output.side {β : B → Bool} {δ : F → Bool}
    {L : B → Mat (words S Q) Q} {T : F → Mat (words S Q) Q}
    (h : Output c b β L) (g : Output c f δ T) :
    Output (B := side B F) c (Sum.elim b f) (Sum.elim β δ) (Sum.elim L T) := by
  rintro (i | j)
  · exact h i
  exact g j

variable {U : Space Q B A} {V : Space Q F C}
    {P : Space (words S Q) B A} {T : Space (words S Q) F C}

theorem Fit.tensor_mem (u : Fit c a b U P) (v : Fit c d f V T)
    {M : Act (words S Q) B A} {N : Act (words S Q) F C} (hm : M ∈ P) (hn : N ∈ T) :
    beside M N ∈ across c (Sum.elim a d) (Sum.elim b f)
      (Sum.elim u.input v.input) (Sum.elim u.output v.output)
      (parallel U V) := by
  let W := across c (Sum.elim a d) (Sum.elim b f)
      (Sum.elim u.input v.input) (Sum.elim u.output v.output) (parallel U V)
  refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (u.inside hm) (v.inside hn)
  · rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
    rw [← beside_mul, ← beside_mul, beside_bank, beside_bank]
    exact factor (hd.side hl) (he.side hr) (parallel_mem hg hh)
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

def Fit.tensor (u : Fit c a b U P) (v : Fit c d f V T) :
    Fit c (Sum.elim a d) (Sum.elim b f) (parallel U V) (parallel P T) where
  input := Sum.elim u.input v.input
  output := Sum.elim u.output v.output
  before := right_parallel u.before v.before
  after := left_parallel u.after v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact u.tensor_mem v hm hn

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
