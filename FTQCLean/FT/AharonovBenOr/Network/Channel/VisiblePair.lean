/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Visible

/-!
# Visible observables under tensor products

The hidden letters agree in each component. For an additional
unobserved component we obtain exactly the identity observable.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

def onLeft (B : Ports) (f : A → C) : A → side C B := fun a => Sum.inl (f a)

def onBoth (f : A → C) (g : B → D) : side A B → side C D := Sum.map f g

theorem hidden_both (f : A → C) (g : B → D) (x y : Wire (side C D) Q) :
    HiddenEq (onBoth f g) x y ↔
      HiddenEq f ((split C D Q) x).1 ((split C D Q) y).1 ∧
      HiddenEq g ((split C D Q) x).2 ((split C D Q) y).2 := by
  constructor
  · intro h
    constructor
    · intro c hc
      apply h (.inl c)
      rintro (a | b)
      · exact fun he => hc a (Sum.inl.inj he)
      exact Sum.inr_ne_inl
    intro d hd
    apply h (.inr d)
    rintro (a | b)
    · exact Sum.inl_ne_inr
    exact fun he => hd b (Sum.inr.inj he)
  rintro ⟨h, k⟩ (c | d) hs
  · exact h c (fun a ha => hs (.inl a) (congrArg Sum.inl ha))
  exact k d (fun b hb => hs (.inr b) (congrArg Sum.inr hb))

theorem hidden_left (f : A → C) (x y : Wire (side C B) Q) :
    HiddenEq (onLeft B f) x y ↔
      HiddenEq f ((split C B Q) x).1 ((split C B Q) y).1 ∧
      ((split C B Q) x).2 = ((split C B Q) y).2 := by
  constructor
  · intro h
    exact ⟨fun c hc => h (.inl c) (fun a he => hc a (Sum.inl.inj he)),
      funext fun b => h (.inr b) (fun _ => Sum.inl_ne_inr)⟩
  rintro ⟨h, k⟩ (c | b) hs
  · exact h c (fun a ha => hs a (congrArg Sum.inl ha))
  exact congrFun k b

theorem expose_both (f : A → C) (g : B → D) (M : Act Q A A) (N : Act Q B B) :
    expose (onBoth f g) (beside M N) = beside (expose f M) (expose g N) := by
  classical
  ext x y
  rw [expose_apply]
  conv_rhs =>
    rw [beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, expose_apply, expose_apply]
  rw [hidden_both, ite_mul, mul_ite, zero_mul, mul_zero]
  split_ifs <;> first | rfl | tauto

theorem expose_left (B : Ports) (f : A → C) (M : Act Q A A) :
    expose (onLeft B f) M = beside (expose f M) 1 := by
  classical
  ext x y
  rw [expose_apply, beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    expose_apply, Matrix.one_apply, hidden_left, ite_mul, mul_ite, zero_mul, mul_zero, mul_one]
  split_ifs <;> first | rfl | tauto

end

end FTQCLean.AharonovBenOr.LevelReduction
