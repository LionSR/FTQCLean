/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Coefficients

/-!
# Tensor products and wire bijections on doubled alphabets
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

theorem matrix_pair (L : Pull Q A B) (M : Pull Q C F) :
    matrix (pullPair L M) = beside (matrix L) (matrix M) := by
  ext i j
  rw [matrix_apply, side_single, pullPair_apply]
  rfl

theorem flip_unit (o : F ≃ B) (x y : Wire F Q) :
    rename o.symm o.symm (Matrix.single x y (1 : ℂ)) =
      Matrix.single (move Q o x) (move Q o y) 1 := by
  ext a b
  have he (z : Wire F Q) (t : Wire B Q) : z = move Q o.symm t ↔ move Q o z = t :=
    (move Q o).eq_symm_apply
  simp only [rename, Matrix.submatrix_apply, Matrix.single_apply, he]

theorem matrix_align (i : C ≃ A) (o : F ≃ B) (L : Pull Q A B) :
    matrix (realign i o L) = rename o i (matrix L) := by
  ext x y
  rw [matrix_apply, realign_apply, flip_unit]
  rfl

def table (U : PullSpace Q A B) : Space (grid Q Q) B A := U.map matrix

theorem inside {L : Pull Q A B} {U : PullSpace Q A B} (hl : L ∈ U) :
    matrix L ∈ table U := ⟨L, hl, rfl⟩

theorem reflect_mem {L : Pull Q A B} {U : PullSpace Q A B} (hl : matrix L ∈ table U) :
    L ∈ U := by
  obtain ⟨M, hm, he⟩ := hl
  exact matrix_injective he ▸ hm

theorem table_top : table (⊤ : PullSpace Q A B) = ⊤ := by
  apply top_unique
  intro M _
  obtain ⟨L, rfl⟩ := matrix_surjective (A := A) (B := B) (Q := Q) (T := Q) M
  exact inside Submodule.mem_top

theorem table_serial (U : PullSpace Q A B) (V : PullSpace Q B C) :
    table (paired cascade U V) = serial (table V) (table U) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine paired_le fun L hl M hm => ?_
    change matrix (L.comp M) ∈ serial (table V) (table U)
    rw [matrix_comp]
    exact serial_mem (inside hm) (inside hl)
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨M, hm, rfl⟩, _, ⟨L, hl, rfl⟩, rfl⟩
  rw [← matrix_comp]
  exact inside (paired_mem cascade hl hm)

theorem table_parallel (U : PullSpace Q A B) (V : PullSpace Q C F) :
    table (paired weaving U V) = parallel (table U) (table V) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine paired_le fun L hl M hm => ?_
    change matrix (pullPair L M) ∈ parallel (table U) (table V)
    rw [matrix_pair]
    exact parallel_mem (inside hl) (inside hm)
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨L, hl, rfl⟩, _, ⟨M, hm, rfl⟩, rfl⟩
  rw [← matrix_pair]
  exact inside (paired_mem weaving hl hm)

theorem table_route (i : C ≃ A) (o : F ≃ B) (U : PullSpace Q A B) :
    table (U.map (realign i o)) = route o i (table U) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    rw [matrix_align]
    exact LevelReduction.route_mem o i (inside hm)
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
  exact ⟨_, ⟨M, hm, rfl⟩, matrix_align _ _ _⟩

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
