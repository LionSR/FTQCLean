/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FreshForwardFourier

/-! # A coincident forward phase fault at the minimum distance budget -/

open Matrix FTQCLean.AharonovBenOr
open FactoryFreshFourierFault JointPhaseExtractionFault

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def node (j : Fin 7) : ZMod 11 := (j.val + 1 : ℕ)

private theorem node_inj : Function.Injective node := by decide

private theorem node_ne_zero (j : Fin 7) : node j ≠ 0 :=
  (show ∀ i, node i ≠ 0 by decide) j

-- At d=2 both insertions may occur, because the sites coincide.
-- The result retains a fixed new raw word and every logical amplitude.
example (r : Fin 7 → ZMod 11) (F : Matrix (ZMod 11) (ZMod 11) ℂ) :
    let D := reedSolomon node 5
    let c := polynomialFourierWeights 11 node node_inj node_ne_zero
    ∃ γ : ZMod 11 × ZMod 11 × ZMod 11 → ℂ, ∀ ψ : Unit × ZMod 11 → ℂ,
      let enc := polynomialJointKet node node_ne_zero 2 ψ
      forwardReplacementPhaseBranch c D r 4 F (dataWeyl 0 (Pi.single 4 7) enc) =
        ∑ t : ZMod 11 × ZMod 11 × ZMod 11, γ t • dataWeyl (Pi.single 4 t.1) 0 enc :=
  forwardReplacement_recovered (R := Unit) node node_inj node_ne_zero (d := 2)
    (by decide) r (Pi.single 4 7) 4 F (forward_phaseBudget (by decide) 4 4 7 (Or.inl rfl))
