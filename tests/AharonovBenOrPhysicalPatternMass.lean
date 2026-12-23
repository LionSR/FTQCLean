/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.PhysicalPatternMass

/-! Regression checks for physical stochastic pattern weights. -/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

open RecoveryFaultSets (jointPair)

-- The two operators need not commute. The later location multiplies on the left.
example {A : Type} [Fintype A] [DecidableEq A] (U : Fin 2 → Unit → Matrix A A ℂ) :
    chronologicalKraus U (fun _ => ()) = U 1 () * U 0 () := by
  simp [chronologicalKraus]

-- A zero-control stochastic event contributes no weight, but two distinct
-- conditional outcomes of a nonzero event still sum to its full weight.
example (v w : Bool → Bool → Unit × Unit → ℂ) (z : ℂ)
    (h : ∀ a, ∑ k, jointPair (v a k) (w a k) = z) :
    (∑ a ∈ (Finset.univ : Finset Bool), ∑ k, jointPair
      ((Real.sqrt (if a then 0 else (1 / 4 : ℝ)) : ℂ) • v a k)
      ((Real.sqrt (if a then 0 else (1 / 4 : ℝ)) : ℂ) • w a k)) = z / 4 := by
  rw [conditionalPattern_jointPair_sum _ (fun a : Bool => if a then 0 else (1 / 4 : ℝ))
    (fun a _ => by cases a <;> norm_num) _ _ _ (fun a _ => h a)]
  simp
  ring

namespace RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

local notation "I" => Fin 1
local notation "W" => Word I 3
local notation "In" => Input I 3
local notation "Out" => Output I 3
local notation "Env" => OtherPorts I 3
local notation "Raw" => JointExtractionFault.Raw I 3

noncomputable local instance patternEnvFinite : Fintype Env := inferInstance

set_option maxHeartbeats 600000 in
-- Elaborating the concrete nested physical port products requires a larger budget.
example (B C : LinearCode (ZMod 3) I) (c : I → (ZMod 3)ˣ) (bX bZ : W)
    (v w : Bool × W → ℂ) :
    (∑ rs : Raw × Raw, jointPair
      ((Real.sqrt (1 / 4 : ℝ) : ℂ) • physicalPatternOutcome B C c bX bZ 1 1 1 1 rs.1 rs.2 v)
      ((Real.sqrt (1 / 4 : ℝ) : ℂ) • physicalPatternOutcome B C c bX bZ 1 1 1 1 rs.1 rs.2 w)) =
        (1 / 4 : ℂ) * jointPair v w := by
  have h := physicalPattern_event_jointPair B C c bX bZ
    (fun _ _ : Unit => (1 : Matrix In In ℂ)) (fun _ _ : Unit => (1 : Matrix Out Out ℂ))
    (fun (_ : Unit) (_ : Unit × Unit) (_ : Unit) => (1 : Matrix In In ℂ))
    (fun (_ : Unit) (_ : Unit × Unit) (_ : Unit) => (1 : Matrix Out Out ℂ))
    ({()} : Finset Unit) (fun _ => 1 / 4) (by intro a ha; norm_num)
    (by intro a ha; simp) (by intro a ha; simp)
    (by intro a ha k; simp) (by intro a ha k; simp) v w
  simpa only [Finset.sum_singleton, Fintype.sum_prod_type, Fintype.sum_unique, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using h

end RecoveryFaultSets
end FTQCLean.AharonovBenOr
