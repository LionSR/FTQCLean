/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ExchangeLinear

/-!
# Changing wire names on both copies of a layer

The blank register follows the input permutation. The proof keeps
the very same spare letter on each renamed coordinate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Switch

def doubled (i : C ≃ A) : side C C ≃ side A A := Equiv.sumCongr i i

theorem pair_align (i : C ≃ A) (o : D ≃ B) (L R : Pull Q A B) :
    pullPair (realign i o L) (realign i o R) =
      realign (doubled i) (doubled o) (pullPair L R) := by
  apply pull_ext
  intro X Y
  rw [pullPair_apply, realign_apply, realign_apply, realign_apply]
  have he : rename (doubled o).symm (doubled o).symm (beside X Y) =
      beside (rename o.symm o.symm X) (rename o.symm o.symm Y) := rfl
  rw [he, pullPair_apply]
  rfl

theorem send_move (o : D ≃ B) (b : B → Bool) (M : Act Q B B) :
    send (b ∘ o) (rename o o M) = rename (doubled o) (doubled o) (send b M) := by
  have he (x : Wire (side D D) Q) :
      move Q o (route (b ∘ o) Q x).2 = (route b Q (move Q (doubled o) x)).2 := by
    funext t
    change (if b (o (o.symm t)) then x (.inr (o.symm t)) else x (.inl (o.symm t))) =
      if b t then x (.inr (o.symm t)) else x (.inl (o.symm t))
    rw [o.apply_symm_apply]
  ext x y
  simp only [send, rename, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ← (move Q o).injective.eq_iff, he]
  have hf (x : Wire (side D D) Q) :
      move Q o (route (b ∘ o) Q x).1 = (route b Q (move Q (doubled o) x)).1 := by
    funext t
    change (if b (o (o.symm t)) then x (.inl (o.symm t)) else x (.inr (o.symm t))) =
      if b t then x (.inl (o.symm t)) else x (.inr (o.symm t))
    rw [o.apply_symm_apply]
  rw [hf, hf]

theorem enter_move (i : C ≃ A) (a : A → Bool) (x y : Wire C Q) :
    move Q (doubled i) (enter (a ∘ i) x y) =
      enter a (move Q i x) (move Q i y) := by
  funext j
  cases j with
  | inl t =>
    change (if a (i (i.symm t)) then y (i.symm t) else x (i.symm t)) =
      if a t then y (i.symm t) else x (i.symm t)
    rw [i.apply_symm_apply]
  | inr t =>
    change (if a (i (i.symm t)) then x (i.symm t) else y (i.symm t)) =
      if a t then x (i.symm t) else y (i.symm t)
    rw [i.apply_symm_apply]

theorem splice_wires (i : C ≃ A) (o : D ≃ B) (a : A → Bool) (b : B → Bool)
    (x : Wire C Q) (L R : Pull Q A B) :
    splice (a ∘ i) (b ∘ o) x (realign i o L) (realign i o R) =
      realign i o (splice a b (move Q i x) L R) := by
  apply LinearMap.ext
  intro M
  rw [← move_back o M, realign_eq, splice_apply, splice_apply, pair_align, send_move,
    realign_eq]
  ext y z
  simp only [rename, Matrix.submatrix_apply, enter_move]

end Switch

end

end FTQCLean.AharonovBenOr.LevelReduction
