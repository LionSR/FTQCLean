/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.PhaseObstruction
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumRotations
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.PhysicalClockSharp
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataCost

/-! # Physical ledger, entangled inputs, coherent noise and negative controls -/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.IntegrationTests

open Repetition Repetition.Quantum PhysicalClock

def chain (t : ℕ) : Program 1 5 t := fun _ => ⟨Equiv.refl _, fun _ => cnot 0 1⟩

theorem reversible (t : ℕ) : Reversible (chain t) :=
  fun _ _ => affine_cnot _ _ (by decide)

-- The target becomes entangled with the control on a coherent input.
example (x : Data 1 5) : computeProgram (chain 1) x (0, 1) = (x (0, 1) ^^ x (0, 0)) := rfl

example (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Budget 1 (ε / 2) (depth 1 (t * 1) (ε / 2)) (chain t) :=
  (Quantum.stochastic_threshold (k := 1) (by decide) (by decide) (reversible t) hε 2).2.1

example (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth 1 (t * 1) ε
    ∀ q : Sites 1 5 t r → SignedClock.Turn,
      (∀ a, 2 * (q a).sine ≤ SignedClock.limit (width 5)) →
      ∀ (u : ℕ) (e : Fin u ≃ Data 1 5 × Bool)
        (ρ : Matrix (Data 1 5 × Bool) (Data 1 5 × Bool) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      traceNorm ((Quantum.rotations q (fun _ => Quantum.all)).observe (chain t) e ρ
        (by decide) (fun _ => .actual) - joint e ρ (logical (chain t))) ≤ ε := by
  intro r q hq
  exact (Quantum.rotations_threshold (k := 1) (by decide) (by decide)
    (reversible t) hε).2.2 q (fun _ => Quantum.all) hq Bool

example (r : ℕ) (a : Address 5 r) :
    ¬∀ ρ, (transmit (by decide) (physicalZ ((0, 1) : Port 1 5) a)).map ρ = ρ :=
  phase_changes_output _ _ _

example : ReuseLE (shared Bool) 2 := shared_count Bool

example : ¬IsLocalStochastic (fun S =>
    ∑ o, (coin (1 / 3) (by norm_num) (by norm_num)).pushJoint
      (fun F _ => pull (shared Bool) F) S o) (fun _ => 1 / 3) :=
  two_flags (by norm_num) (by norm_num)

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

example (t : ℕ) : Fintype.card (Live t) = Fintype.card (Occurrences t) + t * 52 :=
  live_count t

end FTQCLean.AharonovBenOr.IntegrationTests
