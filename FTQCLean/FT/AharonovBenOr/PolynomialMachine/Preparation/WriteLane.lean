/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Interaction
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Verified

/-!
# Writing an external symbol into a polynomial block

The physical transfer uses a single transversal SUM layer. The
output wiring brings the fresh encoded target to the first port
so that the original input is subsequently discarded.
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

def pairPorts (p : ℕ) [Fact p.Prime] :
    Wiring ((cell p).pair (cell p)) (twoCells p) where
  ports := ⟨doublet (.inl ()) (.inr ()), Sum.elim (fun _ => none) some,
    fun i => by cases i <;> rfl, fun i => by cases i <;> rfl⟩
  basis := Equiv.refl _
  law _ i := by cases i <;> rfl

def writeSum (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p × ZMod p) :=
  (controlledAdd id).trans (Equiv.prodComm _ _)

def writeLane (p : ℕ) [Fact p.Prime] :
    Program (polynomialAlphabet p) ((cell p).pair (cell p)) ((cell p).pair (cell p)) :=
  (double .plus).route (pairPorts p) ((Wiring.flip _ _).trans (pairPorts p))

theorem writeLane_exact : (writeLane p).Exact (forwardMatrix (writeSum p)) := by
  intro T ht
  obtain ⟨A, ha, rfl⟩ := Program.route_act ht
  rw [sum_matrix A ha]
  ext x y
  rw [Matrix.submatrix_apply, fwd, fwd]
  change (if (x.2, x.1) = (y.1, y.2 + y.1) then (1 : ℂ) else 0) =
    if x = (y.2 + y.1, y.1) then 1 else 0
  simp [Prod.ext_iff, and_comm]

def writeBatch (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (p : ℕ) [Fact p.Prime] : Program.Batch (fun _ : I => writeLane p) 1 :=
  Program.Batch.assemble _ fun _ => rfl

theorem writeBatch_moves [Nonempty I] (U : Matrix (I → κ × κ) J ℂ) :
    Moves (writeBatch I p).program 1 U
      (Matrix.piKron (fun _ : I => forwardMatrix (writeSum p)) * U) :=
  batch_moves _ (fun _ => forward_gram _) (fun _ => writeLane_exact.line) U

end

end FTQCLean.AharonovBenOr.PolynomialMachine
