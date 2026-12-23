/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Cut
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Grid

/-!
# Transporting a tested response through the exact wire ledger

The test point and the observables use opposite directions of the
same digit equivalence. Occurrence numbers do not change.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

theorem gather_one (M : Pull Q (grid A S) (grid B S)) :
    gather M 1 = blocks (M 1) := by
  rw [gather_apply, Matrix.submatrix_one_equiv]

namespace Net

theorem unroll_point {L : Alphabet (words S Q)} {u : Net L J A B} {h : J → Bool}
    {x : Wire A (words S Q)} {M : Pull Q (grid A S) (grid B S)}
    (hu : u.unroll.AtInput h ((collect A S Q).symm x) M) :
    u.AtInput h x (gather M) := by
  refine ⟨unroll_full _ _ hu.mem, ?_, ?_⟩
  · rw [gather_one]
    exact hu.norm
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, Y, hy, he, rfl⟩ := hu.cut
    refine ⟨gather X, unroll_full _ _ hx, gather Y, unroll_full _ _ hy, ?_, rfl⟩
    rw [gather_one, he]
    exact Matrix.submatrix_one_equiv _
  | _ => exact True.intro

theorem index_point (u : Net G J A B) (i : J → O) (a : O → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (i j) = b j) {x : Wire A Q} {M : Pull Q A B}
    (hu : (u.index i).AtInput a x M) : u.AtInput b x M := by
  refine ⟨by rw [← full_index u i a b he]; exact hu.mem, hu.norm, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, Y, hy, he', rfl⟩ := hu.cut
    refine ⟨X, ?_, Y, ?_, he', rfl⟩
    · rw [← full_index u i a b (fun j hj => he j (by simp [events, hj]))]
      exact hx
    rw [← full_index v i a b (fun j hj => he j (by simp [events, hj]))]
    exact hy
  | _ => exact True.intro

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
