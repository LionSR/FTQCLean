/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.TwoPass
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Pairs

/-!
# Building a recovery layer out of disjoint single-block corrections

The property is checked separately on every block. This construction
carries it through coherent spans, parallel composition, and physical
wire regrouping.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

theorem parallel_blocks {P : Mat X X → Prop} {U : Space X A A} {V : Space X B B}
    (hu : U ≤ onBlocks P A) (hv : V ≤ onBlocks P B) :
    parallel U V ≤ onBlocks P (side A B) := by
  let W := onBlocks P (side A B)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hu hm) (hv hn)
  · rintro _ _ ⟨L, hl, rfl⟩ ⟨R, hr, rfl⟩
    refine Submodule.subset_span ⟨Sum.elim L R, ?_, beside_bank L R⟩
    rintro (i | i)
    · exact hl i
    exact hr i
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

theorem route_blocks {P : Mat X X → Prop} {U : Space X A A}
    (e : B ≃ A) (h : U ≤ onBlocks P A) :
    route e e U ≤ onBlocks P B := by
  let W := onBlocks P B
  rintro _ ⟨M, hm, rfl⟩
  refine Submodule.span_induction (p := fun T _ => rename e e T ∈ W) ?_ ?_ ?_ ?_ (h hm)
  · rintro _ ⟨L, hl, rfl⟩
    exact Submodule.subset_span ⟨_, fun i => hl (e i), rename_bank e L⟩
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro c M _ hm
    exact W.smul_mem c hm

def stripOne (T : Act X one one) : Mat X X :=
  T.submatrix (oneBasis X).symm (oneBasis X).symm

theorem strip_one (T : Act X one one) :
    T = bank (fun _ : one => stripOne T) := by
  rw [one_bank]
  rfl

theorem one_block {P : Mat X X → Prop} {U : Space X one one}
    (h : ∀ T ∈ U, P (stripOne T)) :
    U ≤ onBlocks P one := fun T ht =>
  Submodule.subset_span ⟨_, fun _ => h T ht, strip_one T⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
