/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.DigitStability
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Terminal

/-!
# A logical effect can be applied before or after decoding the physical register
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {β γ : B → Bool} {U : Space Q B A} {V : Space T B A} {D : Act Q B B}
    {a : Adapter Q T}

def digit_filter (e : Fits a.cut U V) (hd : CommutesOn U e.output D) :
    Fits a.cut (filtered D U) (filtered ((a.unpack B).adjoint.map D) V) where
  input := e.input
  output := e.output
  before := filtered_right e.before D
  after := filtered_left e.after hd
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    let W := a.cut.through e.input e.output (filtered D U)
    let E := (a.unpack B).adjoint.map D
    refine Submodule.span_induction (p := fun (N : Act T B A) _ => E * N ∈ W)
      ?_ ?_ ?_ ?_ (e.inside hm)
    · rintro _ ⟨L, R, F, hl, hr, hf, rfl⟩
      unfold E
      rw [← Matrix.mul_assoc, digit_pull a hr hf hd]
      exact a.cut.factor hl hr (filtered_mem _ hf)
    · rw [Matrix.mul_zero]
      exact W.zero_mem
    · intro x y _ _ hx hy
      rw [Matrix.mul_add]
      exact W.add_mem hx hy
    intro z x _ hx
    rw [Matrix.mul_smul]
    exact W.smul_mem z hx

def digit_event (a : Adapter Q T) {u : Net G J A B} {h : J → Bool}
    (hd : StableTest (u.path h) D ∨ ∀ j, h j = false) (v : Terminal G J B) :
    Fits a.cut (v.emerge h (filtered D (u.path h)))
      ((v.guard a).emerge h (filtered ((a.unpack B).adjoint.map D) ((u.guard a).path h))) := by
  have he : CommutesOn (u.path h) (a.fit u h).output D := by
    rcases hd with hd | he
    · exact hd _ (a.fit u h).after
    rw [funext he, Adapter.fit_clean]
    exact commutes_clean _ _
  rcases v with ⟨_ | t, _⟩
  · exact digit_filter (a.fit u h) he
  exact (a.fit t h).compose (digit_filter (a.fit u h) he)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
