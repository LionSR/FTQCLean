/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Lot

/-!
# Columnwise preparation checks

The data D and reserve F use two fields. In the other three fields,
A checks D, E checks B and B then controls D. One compiled column
performs these additions. A final Fourier gate on B is accompanied
by four waits. The physical implementation may use any local number
of scratch wires, all charged in the same column.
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

abbrev TripleField (p : ℕ) := (ZMod p × ZMod p) × ZMod p

abbrev FiveField (p : ℕ) := (ZMod p × ZMod p) × TripleField p

def comparePerm (p : ℕ) : Equiv.Perm (FiveField p) where
  toFun
    | ((d, f), (a, e), b) => ((d + b, f), (a + d, e + b), b)
  invFun
    | ((x, f), (v, w), b) => ((x - b, f), (v - (x - b), w - b), b)
  left_inv := by rintro ⟨⟨d, f⟩, ⟨a, e⟩, b⟩; simp
  right_inv := by rintro ⟨⟨x, f⟩, ⟨v, w⟩, b⟩; simp

def lastFourier (p : ℕ) [Fact p.Prime] : Program (polynomialAlphabet p) (five p) (five p) :=
  let u := hold (duo p)
  u.par (u.par (fourier 1) (hold_time _)) (Program.par_time _ _ _).symm

def checkTurn (p : ℕ) [Fact p.Prime] : Matrix (FiveField p) (FiveField p) ℂ :=
  let U := (1 : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ)
  U ⊗ₖ (U ⊗ₖ weightedFourier p 1)

theorem check_exact : (lastFourier p).Exact (checkTurn p) :=
  (hold_exact _).par ((hold_exact _).par (fourier_matrix _) (hold_time _))
    (Program.par_time _ _ (hold_time _)).symm

theorem check_gram : (checkTurn p)ᴴ * checkTurn p = 1 := by
  have h := one_mem (Matrix.unitaryGroup (κ × κ) ℂ)
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.kronecker_mem_unitary h
    (Matrix.kronecker_mem_unitary h (weightedFourier_unitary p 1)))

def examined (U : Matrix (I → FiveField p) J ℂ) :=
  Matrix.piKron (fun _ : I => checkTurn p) * couple (comparePerm p) U

variable [Nonempty I]

def testColumns (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ)
    [Fact p.Prime] :=
  (applyAll (five p) I (comparePerm p)).seq
    (Program.Batch.assemble (t := (lastFourier p).time)
      (fun _ : I => lastFourier p) (fun _ => rfl)).program

theorem test_moves (U : Matrix (I → FiveField p) J ℂ) (k : ℕ) :
    Moves (testColumns I p) k U (examined U) :=
  Moves.seq (apply_moves _ _ _) (batch_moves _ (F := fun _ => checkTurn p)
    (fun _ => check_gram) (fun _ => check_exact.line) _)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
