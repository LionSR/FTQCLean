/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Threshold

/-!
# Circuit tests for the supplied code on a second hardware alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Transit

#check Definition20.theorem14_selected_hardware
#check Definition20.theorem14_selected_dimensions
#check Transit.Built.checked
#check Transit.panel_report
#check Transit.Probe.deploy
#check Transit.OnHardware.guarantee
#check Transit.lower_full
#check Transit.matrix_injective
#check Transit.priced

private def measuredId (Q A : Ports) : Alphabet Q where
  Symbol := Unit
  input _ := A
  output _ := A
  gate _ := (SupportedChannel.compute (id : Wire A Q → Wire A Q)).channel
  complete _ := (SupportedChannel.compute (id : Wire A Q → Wire A Q)).tp

/-- Keeping clean Kraus operators independently on the two sides allows
the identity even for a complete measurement. The full replacement
space rules it out as soon as the register has distinct basis states. -/
example (x y : Wire A Q) (h : x ≠ y) :
    let G := measuredId Q A
    let u : Net G Unit A A := Net.gate () ()
    (LinearMap.id : Pull Q A A) ∈ LevelReduction.cross (u.path (fun _ => false)) ∧
    (LinearMap.id : Pull Q A A) ∉ u.full (G.intact _) (fun _ => false) := by
  intro G u
  constructor
  · have hi : (1 : Act Q A A) ∈ u.path (fun _ => false) := by
      have he : (1 : Act Q A A) = ∑ i : Wire A Q, Matrix.single i i 1 := by
        ext a b
        simp [Matrix.sum_apply, Matrix.one_apply, Matrix.single_apply, ite_and]
      rw [he]
      refine (u.path (fun _ => false)).sum_mem ?_
      intro i _
      change Matrix.single i i (1 : ℂ) ∈ Submodule.span ℂ
        (Set.range (fun j : Wire A Q => Matrix.single j j (1 : ℂ)))
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [← sandwich_one]
    exact cross_mem hi hi
  let K := (SupportedChannel.compute (id : Wire A Q → Wire A Q)).channel
  change (LinearMap.id : Pull Q A A) ∉ Submodule.span ℂ {K.adjoint.map}
  intro hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hh : K.adjoint.map (Matrix.single x y 1) x y = 0 := by
    change (∑ i : Wire A Q, (Matrix.single i i (1 : ℂ))ᴴ * Matrix.single x y (1 : ℂ) *
      ((Matrix.single i i (1 : ℂ))ᴴ)ᴴ : Act Q A A) x y = 0
    simp [Matrix.sum_apply, Matrix.conjTranspose_single, Matrix.single_apply, ite_and, h]
  have hi := congrArg (fun L : Pull Q A A => L (Matrix.single x y 1) x y) hc
  simp [hh] at hi

/-- Every hardware pin is a raw copy. The digit conversion happens at
the first gate in the executed circuit. -/
example (g : Adapter Q (words S T)) (a : Adapter T (words X Q))
    (j : C → grid A X) (x : Wire A T) :
    InputMap.value (recode g a j) (x ∘ pins S j) = g.load (a.load x ∘ j) :=
  recode_load g a j x

example (a : Adapter Q T) (u : Net G J A B) (v : Net G J B C) (h : J → Bool)
    {L : Pull T A C} (hl : L ∈ ((u.thenDo v).guard a).full ((G.guard a).intact _) h) :
    a.lowerPull L ∈ (u.thenDo v).full (G.intact _) h :=
  lower_full _ _ _ hl

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
