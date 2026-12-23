/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Hardware
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.BankPlan

/-!
# Synchronizing a protected operation with charged waits

After the body, add a positive number of ticks on every live
output site. The incoming and outgoing column budgets survive the
extra waits. A slot number is subsequently assigned to every wait.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] [Nonempty I]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y} [Occupied M]
  {P : Program (polynomialAlphabet p) (L.many I) (M.many I)}

def padded (P : Program G₁ (L.many I) (M.many I)) (w : ℕ) :=
  P.seq (delay M I (w - P.time))

theorem padded_time {w : ℕ} (hw : P.time ≤ w) : (padded P w).time = w + 1 := by
  rw [padded, Program.seq_time, delay_time]
  omega

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem Moves.pad {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {k : ℕ}
    (h : Moves P k U V) (w : ℕ) : Moves (padded P w) k U V :=
  fun hn ha => Moves.seq h (delay_moves _ _) hn ha

variable {c : Coding (fieldPorts p) (Ports.of I)} {t w : ℕ}

def protectedPart (b : BankPlan G₁ c L.ports t) (hc : SiteCode c 1)
    (U : Space Σp M.ports L.ports) {V : Act Σp M.ports L.ports} (hv : V ∈ U)
    (P : Program G₁ (L.many I) (M.many I)) (hw : P.time ≤ w)
    (h : Moves P 1 (L.encoded c.encode) (M.encoded c.encode * Layout.readGate M L V)) :
    TimedPart G₁ c U (t + (t + (w + 1))) :=
  b.guard hc U (padded P w).net (padded P w).timed (padded_time hw)
    fun he => Moves.carries hc le_rfl hv (Moves.pad h w) he

end

end FTQCLean.AharonovBenOr.PolynomialMachine
