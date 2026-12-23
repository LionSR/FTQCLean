/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerLibrary
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineChannel

/-!
# Clocked replacement by actual field gates

A one-step hold is installed on every external wire during padding.
The work and duration estimates hold across the entire source alphabet.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

attribute [local instance] PolynomialMachine.prime17
local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

theorem machine_complete : Script.Complete G₁ := by
  refine Script.complete_of_programs ?_ ?_
  · intro A ha
    let L := Script.bus Q₁ A
    let : Occupied L := ⟨ha⟩
    let : Nonempty (fieldPorts 17).Carrier := ⟨(0 : ZMod 17)⟩
    exact ⟨_, Script.pulse_of_line (hold L) (hold_time L) (hold_exact L).line⟩
  intro A B
  exact compile_channel (Script.bus Q₁ A) (Script.bus Q₁ B)

theorem machine_library {F : Alphabet (fieldPorts 17)} (h : F.Bounded b) :
    ∃ w d, 0 < w ∧ Script.Library F G₁ w d :=
  machine_complete.library h

end

end FTQCLean.AharonovBenOr.LevelReduction
