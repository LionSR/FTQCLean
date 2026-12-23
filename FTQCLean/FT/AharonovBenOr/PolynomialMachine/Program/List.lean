/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Tick
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Columns

/-!
# Timed sequential evaluation of an arithmetic schedule

A final delay is included even if the gate list is empty.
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

open FeedbackGate FeedbackCircuit

variable [Fintype I] [DecidableEq I]

def linearize (L : Layout Σp X) (e : I ≃ L.ports) : Wiring L (Wₚ I) where
  ports := e
  basis := L.unpack.symm.trans (Equiv.arrowCongr e.symm (Equiv.refl κ))
  law _ _ := rfl

def listProgram [Nonempty I] (h : 4 ≤ Fintype.card I) :
    List (FeedbackGate I p) → Program G₁ (Wₚ I) (Wₚ I)
  | [] => hold _
  | g :: gs => (tick h g).seq (listProgram h gs)

theorem list_time [Nonempty I] (h : 4 ≤ Fintype.card I) (gs : List (FeedbackGate I p)) :
    (listProgram h gs).time = gs.length + 1 := by
  induction gs with
  | nil => exact hold_time _
  | cons g gs ih =>
    rw [listProgram, Program.seq_time, tick_time, ih, List.length_cons]
    omega

theorem list_exact [Nonempty I] (h : 4 ≤ Fintype.card I) (gs : List (FeedbackGate I p)) :
    (listProgram h gs).Exact (forwardMatrix (schedulePerm gs)) := by
  induction gs with
  | nil =>
    rw [listProgram, schedulePerm, perm_id]
    exact hold_exact _
  | cons g gs ih =>
    have hs := (tick_exact h g).seq ih
    rw [perm_seq] at hs
    exact hs

abbrev Aux (n : ℕ) := Fin (n + 1) ⊕ Fin 2

abbrev tableLayout (q : ℕ) [Fact q.Prime] (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  ((registers q I).pair (registers q I)).pair (registers q (Aux n))

def packTable (q : ℕ) [Fact q.Prime] (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Wiring (tableLayout q I n) (registers q (Site I n)) :=
  linearize _ (Site.address.trans (Equiv.sumAssoc I I (Aux n)).symm)

theorem table_zero (n : ℕ) (x y : I → κ) :
    (packTable p I n).basis ((x, y), origin (Wₚ (Aux n))) = clean x y := by
  funext i
  cases i <;> rfl

instance {n : ℕ} : Nonempty (Site I n) := ⟨.factor⟩

omit [DecidableEq I] in
theorem table_room [Nonempty I] (n : ℕ) : 4 ≤ Fintype.card (Site I n) := by
  rw [Site.card]
  have := Fintype.card_pos (α := I)
  omega

end

end FTQCLean.AharonovBenOr.PolynomialMachine
