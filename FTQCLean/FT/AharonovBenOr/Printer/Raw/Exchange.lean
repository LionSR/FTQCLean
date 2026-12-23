/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Table
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Billing

/-!
# The stochastic and signed comparisons for every realization of the printed file
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock

local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}
variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}

theorem issue_qudit [Nonempty T] {I : Ports} {z : Rows W I (ports T r A) (ports T r B)}
    (hl : M.Halts (query u k) l) (hp : p.Parses l)
    (hz : Indexed z.net (hardwareOrder T Sites Q₁ r A) (hardwareOrder T Sites Q₁ r B) p)
    (hc : C.Holds u z.net s ε)
    (hr : ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
        (f : LevelReduction.Wire B T → O),
      physicalAccuracy z (Entrance.copies Sites T Q₁ r x) (f ∘ readQudits g a r B)
        (Entrance.expected u x f) μ ε) :
    QuditFile M C u s k r g a l p μ ε := by
  have ha := hardware_order T Sites Q₁ r A
  have hb := hardware_order T Sites Q₁ r B
  refine ⟨hl, hp [], hp.count_eq, hz.inputs.trans (ports_size _ _ _),
    hz.outputs.trans (ports_size _ _ _), ⟨I, z, hz.layout ha hb⟩, ?_⟩
  intro L _ X Y v e d hv
  obtain ⟨i, o, j, m, hi, ho, he⟩ := hz.exchange ha hb hv
  obtain ⟨hn, ht, hc⟩ := he.billing hc
  refine ⟨hn, ht, he.size.2, he.clock.symm.trans hz.ticks.symm, hc, i, o, hi, ho, ?_⟩
  intro x O _ _ f
  apply physicalAccuracy_transport he _ (hr x O f)
  intro w
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
