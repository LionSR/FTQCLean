/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.PhaseSum

/-!
# Exact candidate amplitudes

Conditioning on a raw triple leaves the reserve independent of the
data. The coherent sum still includes every value of the probe word.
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

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

def viewData (r : Records) : Wd := fun i => (r i).1.1

def viewGuard (r : Records) : Wd := fun i => (r i).1.2

def viewPhase (r : Records) : Wd := fun i => (r i).2

def compareTerm (a : Lot I p) (r : Records) (x b : Wd) : ℂ :=
  phaseKernel (viewPhase r) b * (a.data (x - b) () *
    ((a.tap (viewData r - (x - b)) () * a.guard (viewGuard r - b) ()) * a.control b ()))

def candidate (a : Lot I p) (r : Records) : SeedColumn I p :=
  Matrix.of fun x _ => ∑ b, compareTerm a r x b

theorem examined_rows (a : Lot I p) (r : Records) :
    rows (examined a.state) r = zipped (candidate a r) a.spare := by
  ext u j
  let x : Wd := fun i => (u i).1
  let y : Wd := fun i => (u i).2
  let v : Pairs := fun i => (r i).1
  change (Matrix.piKron (fun _ : I => checkTurn p) * couple (comparePerm p) a.state)
    (staged u v (viewPhase r)) () =
      (∑ b, compareTerm a r x b) * a.spare y ()
  rw [fifth_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [couple, perm_pull]
  change phaseKernel (viewPhase r) b * ((a.data (x - b) () * a.spare y ()) *
    ((a.tap (viewData r - (x - b)) () * a.guard (viewGuard r - b) ()) * a.control b ())) = _
  unfold compareTerm
  ring

theorem term_present {a : Lot I p} {r : Records} {x : Wd} (hx : candidate a r x () ≠ 0) :
    ∃ b, a.data (x - b) () ≠ 0 ∧ a.tap (viewData r - (x - b)) () ≠ 0 ∧
      a.guard (viewGuard r - b) () ≠ 0 ∧ a.control b () ≠ 0 := by
  by_contra hn
  apply hx
  change (∑ b, compareTerm a r x b) = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  unfold compareTerm
  by_contra h
  have he := right_ne_zero_of_mul h
  have hk := right_ne_zero_of_mul he
  have hu := left_ne_zero_of_mul hk
  exact hn ⟨b, left_ne_zero_of_mul he, left_ne_zero_of_mul hu,
    right_ne_zero_of_mul hu, right_ne_zero_of_mul hk⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine
