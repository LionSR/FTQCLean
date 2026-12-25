/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RoutedCP.Hamiltonian
import FTQCLean.FT.Noise.HamiltonianBathDynamics

/-!
# Hamiltonian noise with any dynamics of the bath

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Section 15.8.3,
Definition 15.2 (p. 308) and Theorem 15.5 (p. 309). In Definition 15.2 the bath can be any quantum
system and nothing is asked of its Hamiltonian `H_B`, which may be unbounded: the noise strength
bounds the coupling only. `MemTower.SiteSpec.HamClose` speaks of the models whose Hamiltonian of the
bath is a bounded operator (`HamNoise.HamModel.IsRegular`). This file removes that condition from
every theorem that concludes `SiteSpec.HamClose`.

Let the bath evolve by itself by unitary operators `U s`. The evolution of computer and bath is the
evolution in the interaction picture of the bath followed by `1 ⊗ U T`
(`HamNoise.HamModel.bathEvolution`). The interaction picture is a model without Hamiltonian of the
bath whose coupling terms have the same norms and the same locations, and an operator on the bath
alone that preserves norms does not change the outcome distribution of the computer.

## Main statements

* `QCoh.outDistQ_matB_one`: an operator on the bath alone that preserves norms does not change the
  outcome distribution.
* `HilbertMB.MemTower.SiteSpec.HamClose.statDist_bathEvolution_le`: **the bound of
  `SiteSpec.HamClose` for any dynamics of the bath.**
-/

open Finset

namespace QCoh

open QHam CoherentTower

variable {X : Type} [Fintype X] [DecidableEq X] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {Out : Type} [DecidableEq Out]

/-- **An operator on the bath alone that preserves norms does not change the outcome
distribution** of the computational-basis measurement of the computer. -/
theorem outDistQ_matB_one (f : X → Out) {E : H →L[ℂ] H} (hE : ∀ v, ‖E v‖ = ‖v‖)
    (Ψ : StateSp X H) : outDistQ f (matB 1 E Ψ) = outDistQ f Ψ := by
  funext o
  unfold outDistQ
  refine sum_congr rfl fun p _ => ?_
  rw [matB_apply, sum_eq_single p (fun y _ hy => by rw [Matrix.one_apply_ne' hy, zero_smul])
    (by simp), Matrix.one_apply_eq, one_smul, hE]

end QCoh

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam QCoh MemEC CoherentTower NonMarkovianModel

universe w

namespace MemTower

open SteaneKit

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} [Fintype Out] [DecidableEq Out]
  {u : Prop} {T : SiteSpec S Q Out} {h : ∀ j, InjOK u (T.spec.kind j).op} {η : ℝ} {m : ℕ}
  {ν : Out → ℝ} {ε : ℝ}

/-- **Hamiltonian noise with any dynamics of the bath** (Definition 15.2, Theorem 15.5): the bound
of `SiteSpec.HamClose` holds for every bath whose own evolution is given by unitary operators
`U s`, whatever its Hamiltonian, when the coupling terms have norm at most `η`, at most `m` of them
act at each location, and they are integrable in the interaction picture of the bath; the
evolution is `HamNoise.HamModel.bathEvolution`. -/
theorem SiteSpec.HamClose.statDist_bathEvolution_le (hT : SiteSpec.HamClose.{w} T h η m ν ε)
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (b : (T.kitCirc h).Rec) (M : HamNoise.HamModel (HamNoise.kitData (T.kitCirc h) b) H r)
    {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular)
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) {ι : Type} (ρ : BathMixture H ι) :
    statDist (ρ.law fun h₀ => outDistQ (T.kitCirc h).readR
      (M.bathEvolution U (tensV (HamNoise.kitInput (T.kitCirc h) b) h₀))) ν ≤ ε := by
  have hT' := hT H b (M.interactionPicture U) hM
    (fun a x hx => (HamNoise.HamModel.norm_interactionPicture_hSB hU a x).trans_le (hη a x hx))
    hm ρ
  have e : (fun h₀ => outDistQ (T.kitCirc h).readR
      (M.bathEvolution U (tensV (HamNoise.kitInput (T.kitCirc h) b) h₀))) =
      fun h₀ => outDistQ (T.kitCirc h).readR
        ((M.interactionPicture U).evolution (tensV (HamNoise.kitInput (T.kitCirc h) b) h₀)) :=
    funext fun h₀ => by
      rw [HamNoise.HamModel.bathEvolution, mul_apply_eq_comp,
        outDistQ_matB_one _ (ContinuousLinearMap.norm_map_of_mem_unitary (hU _))]
  rw [e]
  exact hT'

end MemTower

end HilbertMB
