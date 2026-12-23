/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Hardware

/-!
# Input digits and arbitrary classical readout

Regrouping is just a permutation of the basis, at both the ideal
source and the noisy physical target.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open SupportedChannel

variable {L : Alphabet (words S Q)} [DecidableEq O]

theorem Entrance.density_unroll (x : Wire A (words S Q)) :
    density ((collect A S Q).symm x) =
      (density x).submatrix (collect A S Q) (collect A S Q) := by
  let : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩
  rw [density_formula, density_formula]
  ext y z
  simp only [loadWord, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Equiv.eq_symm_apply, Fintype.sum_unique]

theorem born_blocks (X : Act Q (grid B S) (grid B S)) (f : Wire B (words S Q) → O) :
    born (f ∘ collect B S Q) X = born f (blocks X) := by
  funext z
  unfold born mass
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (collect B S Q) _ _ (fun _ => rfl)

theorem Net.unroll_born (u : Net L J A B) (h : J → Bool) (d : Hardware L.unroll J)
    (x : Wire A (words S Q)) (f : Wire B (words S Q) → O) :
    born (f ∘ collect B S Q) ((u.unroll.run h d).map (Entrance.density ((collect A S Q).symm x))) =
      born f ((u.run h d.grouped).map (Entrance.density x)) := by
  rw [Entrance.density_unroll, born_blocks, ← regroup_apply, unroll_run]

theorem Entrance.expected_unroll (u : Net L J A B)
    (x : Wire A (words S Q)) (f : Wire B (words S Q) → O) :
    expected u.unroll ((collect A S Q).symm x) (f ∘ collect B S Q) = expected u x f :=
  u.unroll_born (fun _ => false) (L.unroll.intact J) x f

theorem Net.LocalOutput.unroll [Fintype O] {u : Net L J A B}
    {x : Wire A (words S Q)} {f : Wire B (words S Q) → O} {p : O → ℝ}
    (h : u.LocalOutput x f p q ε) :
    u.unroll.LocalOutput ((collect A S Q).symm x) (f ∘ collect B S Q) p q ε := by
  intro η hη hr d hd
  rw [noisy, u.unroll_born]
  exact h _ hη hr _ (hd.grouped hη)

end

end FTQCLean.AharonovBenOr.LevelReduction
