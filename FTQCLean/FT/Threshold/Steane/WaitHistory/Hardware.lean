/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.WaitHistory.Instrument
import FTQCLean.FT.Threshold.Steane.WaitHistory.Gate

/-!
# Hardware equations for time-ordered data waits

Late tensor products act on the resident data after the selected CNOT and before
the joint record is contracted. With no waits one recovers the detector-only
instrument. At the first factory clock the equation recovers the physical
decoder-boundary calculation on every incoming syndrome.
-/

open Matrix Finset QuantumCircuit Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.Layout.ThreeRound Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.WaitHistory

/-- Apply all time-ordered data waits to each fixed setting of the two candidate registers. -/
noncomputable def residentWait (w : Waits) (cs : List Clock) (d : ThreeKet) : ThreeKet :=
  fun x B => clockRun w cs (fun y => d y B) x

def silent (f : ECLabel) : EC := fun p a => .ofHalf ⟨f p a,0⟩

theorem no_clocks (cs : List Clock) (P : Pauli Wire) : accumulate 0 cs P = P := by
  induction cs generalizing P with
  | nil => rfl
  | cons k ks ih =>
    simpa only [accumulate, List.foldl_cons, Pi.zero_apply, show pauli 0 = 1 from rfl, one_mul]
      using ih P

def pulse (q : Clock) (v : Label) : Waits := fun k => if k = q then v else 0

theorem accumulate_pulse (q : Clock) (v : Label) (cs : List Clock) (P : Pauli Wire) :
    accumulate (pulse q v) cs P = (pauli v) ^ cs.count q * P := by
  induction cs generalizing P with
  | nil => simp [accumulate]
  | cons k ks ih =>
    change accumulate _ ks (pauli (pulse q v k) * P) = _
    rw [ih]
    by_cases eq : k = q <;>
      simp [pulse, eq, show pauli 0 = 1 from rfl, pow_succ, mul_assoc]

theorem first_counts : ∀ b : Bool,
    (early b).count (.factory 0) = 1 ∧ (late b).count (.factory 0) = 0 := by decide

def entrance (f : ECLabel) (v : Label) : EC
  | .first, .bit => .ofHalf ⟨f .first .bit, pulse (.factory 0) v⟩
  | p, a => .ofHalf ⟨f p a,0⟩

end Steane713.Syndrome.WaitHistory
