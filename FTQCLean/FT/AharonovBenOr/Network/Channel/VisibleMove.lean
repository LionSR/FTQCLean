/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Visible

/-!
# Changing the names of visible and hidden wires

A commuting square suffices. No order on the ports and no fixed
choice of a complement is needed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {f : A → B} {g : C → D} {i : C ≃ A} {j : D ≃ B}

theorem hidden_move (h : ∀ a, j (g a) = f (i a)) (x y : Wire D Q) :
    HiddenEq g x y ↔ HiddenEq f (move Q j x) (move Q j y) := by
  constructor
  · intro he b hb
    apply he (j.symm b)
    intro c hc
    apply hb (i c)
    rw [← h, hc, Equiv.apply_symm_apply]
  intro he d hd
  have e := he (j d) (fun a ha => hd (i.symm a) (j.injective (by
    rw [h, Equiv.apply_symm_apply, ha])))
  change x (j.symm (j d)) = y (j.symm (j d)) at e
  rwa [Equiv.symm_apply_apply] at e

theorem visible_move (h : ∀ a, j (g a) = f (i a)) (x : Wire D Q) :
    move Q i (x ∘ g) = move Q j x ∘ f := by
  funext a
  change x (g (i.symm a)) = x (j.symm (f a))
  exact congrArg x (j.injective (by rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

theorem expose_move (h : ∀ a, j (g a) = f (i a)) (M : Act Q A A) :
    expose g (rename i i M) = rename j j (expose f M) := by
  classical
  ext x y
  rw [expose_apply, rename, rename, Matrix.submatrix_apply, Matrix.submatrix_apply,
    expose_apply, hidden_move h, visible_move h, visible_move h]

theorem move_back (i : C ≃ A) (M : Act Q C C) :
    rename i i (rename i.symm i.symm M) = M := by
  ext x y
  change M (move Q i.symm (move Q i x)) (move Q i.symm (move Q i y)) = _
  have h (z : Wire C Q) : move Q i.symm (move Q i z) = z := by
    funext c
    exact congrArg z (i.symm_apply_apply c)
  rw [h, h]

end

end FTQCLean.AharonovBenOr.LevelReduction
