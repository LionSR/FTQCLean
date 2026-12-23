/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Hardware

/-!
# Fresh sources in a banked layout

There is only one empty word. The incoming matrix on this
boundary can therefore contribute only an overall scalar.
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

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {M : Layout (fieldPorts p) X} {k : ℕ}
    {P : Program (polynomialAlphabet p) (vacuum p) (M.many I)}

def liftSource (P : Program G₁ ∅ₚ (M.many I)) : Program G₁ ((vacuum p).many I) (M.many I) :=
  P.route (nilView p I).symm (Wiring.refl _)

omit [Fintype X] [DecidableEq X] in
theorem lift_time : (liftSource P).time = P.time := rfl

theorem Source.moves {V : Matrix (I → X) Unit ℂ} (hp : Source P V k)
    (U : Matrix (I → Unit) Unit ℂ) : Moves (liftSource P) k U V := by
  intro n A hn ha
  obtain ⟨B, hb, rfl⟩ := Program.route_act ha
  obtain ⟨s, hs, hm⟩ := hp hn hb
  refine ⟨s, hs, ?_⟩
  intro t T _ _
  have eq : B.submatrix (Wiring.refl (M.many I)).basis (nilView p I).symm.basis * T =
      T (fun _ => ()) () • B := by
    ext x i
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [eq]
  exact Submodule.smul_mem _ _ (window_mono subset_union_left _ hm)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
